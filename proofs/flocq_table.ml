(* flocq_table.ml — Binary output of Flocq oracle results + OCaml remainder *)

(* Alias zarith modules before Flocq_extracted shadows them *)
module ZA = Z  (* zarith's Z *)
module QA = Q  (* zarith's Q *)

open Flocq_extracted

let z_of_int = Big_int_Z.big_int_of_int
let int_of_z = Big_int_Z.int_of_big_int

(* IEEE 754 remainder via exact rational arithmetic.
   rem(x,y) = x - n*y where n = roundTiesToEven(x/y). *)
let oracle_rem zmw zew za zb =
  let mw = int_of_z zmw and ew = int_of_z zew in
  let bias = (1 lsl (ew - 1)) - 1 in
  let a = int_of_z za and b = int_of_z zb in
  let pw = 1 + ew + mw in
  let max_exp = (1 lsl ew) - 1 in
  let is_nan v = ((v lsr mw) land max_exp) = max_exp && (v land ((1 lsl mw) - 1)) <> 0 in
  let is_inf v = ((v lsr mw) land max_exp) = max_exp && (v land ((1 lsl mw) - 1)) = 0 in
  let is_zero v = (v land ((1 lsl (mw + ew)) - 1)) = 0 in
  let sign_of v = (v lsr (pw - 1)) land 1 in
  if is_nan a || is_nan b || is_inf a || is_zero b then
    z_of_int ((max_exp lsl mw) lor (1 lsl (mw - 1)))  (* canonical NaN *)
  else if is_zero a then za
  else if is_inf b then za
  else
    let to_q v =
      let s = sign_of v in
      let exp_bits = (v lsr mw) land max_exp in
      let sig_bits = v land ((1 lsl mw) - 1) in
      let m, e =
        if exp_bits = 0 then (ZA.of_int sig_bits, 1 - bias - mw)
        else (ZA.of_int ((1 lsl mw) + sig_bits), exp_bits - bias - mw) in
      let scale =
        if e >= 0 then QA.of_bigint (ZA.shift_left ZA.one e)
        else QA.make ZA.one (ZA.shift_left ZA.one (-e)) in
      let r = QA.mul (QA.of_bigint m) scale in
      if s = 1 then QA.neg r else r in
    let xq = to_q a and yq = to_q b in
    let q = QA.div xq yq in
    (* Round to nearest integer, ties to even *)
    let n =
      let num = QA.num q and den = QA.den q in
      let d = ZA.ediv num den in
      let r = ZA.erem num den in
      let two_r_abs = ZA.abs (ZA.mul (ZA.of_int 2) r) in
      let cmp = ZA.compare two_r_abs den in
      if cmp < 0 then d
      else if cmp > 0 then (if ZA.sign r >= 0 then ZA.add d ZA.one else ZA.sub d ZA.one)
      else (if ZA.is_even d then d
            else if ZA.sign r >= 0 then ZA.add d ZA.one else ZA.sub d ZA.one) in
    let rem_q = QA.sub xq (QA.mul (QA.of_bigint n) yq) in
    if QA.sign rem_q = 0 then
      z_of_int (if sign_of a = 1 then 1 lsl (pw - 1) else 0)
    else
      let result_sign = if QA.sign rem_q < 0 then 1 else 0 in
      let abs_rem = QA.abs rem_q in
      (* Find exponent *)
      let e = ref 0 in
      let pow2 = ref QA.one in
      while QA.compare (QA.mul !pow2 (QA.of_int 2)) abs_rem <= 0 do
        incr e; pow2 := QA.mul !pow2 (QA.of_int 2) done;
      while QA.compare !pow2 abs_rem > 0 do
        decr e; pow2 := QA.mul !pow2 (QA.make ZA.one (ZA.of_int 2)) done;
      let biased_exp = !e + bias in
      if biased_exp <= 0 then
        (* Subnormal *)
        let scale = ZA.shift_left ZA.one (bias + mw - 1) in
        let sig_bits = QA.to_bigint (QA.mul abs_rem (QA.of_bigint scale)) in
        z_of_int ((result_sign lsl (pw - 1)) lor (ZA.to_int sig_bits))
      else
        (* Normal *)
        let sig_q = QA.sub (QA.div abs_rem !pow2) QA.one in
        let sig_bits = ZA.to_int (QA.to_bigint (QA.mul sig_q (QA.of_bigint (ZA.shift_left ZA.one mw)))) in
        z_of_int ((result_sign lsl (pw - 1)) lor (biased_exp lsl mw) lor sig_bits)


(* ============================================================ *)
(* Integer ↔ Float conversions via exact rational arithmetic     *)
(* ============================================================ *)

(* Round a rational to the nearest float in format (mw, ew), return packed bits.
   This is the core of both int_to_float and the rounding step of float_to_int. *)
let round_q_to_float mw ew rm_int q =
  if QA.sign q = 0 then ZA.zero
  else
    let bias = (1 lsl (ew - 1)) - 1 in
    let max_exp = (1 lsl ew) - 1 in
    let pw = 1 + ew + mw in
    let result_sign = if QA.sign q < 0 then 1 else 0 in
    let abs_q = QA.abs q in
    (* Find exponent: largest e such that 2^e <= abs_q *)
    let e = ref 0 in
    let pow2 = ref QA.one in
    while QA.compare (QA.mul !pow2 (QA.of_int 2)) abs_q <= 0 do
      incr e; pow2 := QA.mul !pow2 (QA.of_int 2) done;
    while QA.compare !pow2 abs_q > 0 do
      decr e; pow2 := QA.mul !pow2 (QA.make ZA.one (ZA.of_int 2)) done;
    (* abs_q in [2^e, 2^(e+1)), significand = abs_q / 2^e in [1, 2) *)
    let biased_exp = !e + bias in
    if biased_exp >= max_exp then
      (* Overflow — return inf or max depending on rounding mode *)
      let max_biased = max_exp - 1 in
      let max_sig = (1 lsl mw) - 1 in
      let round_to_inf = match rm_int with
        | 0 | 1 -> true  (* RNE, RNA: round to inf *)
        | 2 -> result_sign = 0  (* RTP: inf if positive *)
        | 3 -> result_sign = 1  (* RTN: inf if negative *)
        | _ -> false  (* RTZ: max *)
      in
      if round_to_inf then
        ZA.of_int ((result_sign lsl (pw - 1)) lor (max_exp lsl mw))
      else
        ZA.of_int ((result_sign lsl (pw - 1)) lor (max_biased lsl mw) lor max_sig)
    else if biased_exp <= 0 then begin
      (* Subnormal or underflow *)
      (* Subnormal: sig = abs_q / 2^(1-bias) * 2^mw, no hidden bit *)
      let scale_exp = bias + mw - 1 in
      let scaled = QA.mul abs_q (QA.of_bigint (ZA.shift_left ZA.one scale_exp)) in
      let m_floor = QA.to_bigint scaled in
      let m_frac = QA.sub scaled (QA.of_bigint m_floor) in
      let half = QA.make ZA.one (ZA.of_int 2) in
      let cmp = QA.compare m_frac half in
      let round_up = match rm_int with
        | 0 -> cmp > 0 || (cmp = 0 && ZA.is_odd m_floor)
        | 1 -> cmp >= 0
        | 2 -> result_sign = 0 && QA.sign m_frac <> 0
        | 3 -> result_sign = 1 && QA.sign m_frac <> 0
        | _ -> false
      in
      let m = if round_up then ZA.add m_floor ZA.one else m_floor in
      let mi = ZA.to_int m in
      if mi >= (1 lsl mw) then
        (* Rounded up to smallest normal *)
        ZA.of_int ((result_sign lsl (pw - 1)) lor (1 lsl mw))
      else if mi = 0 then
        ZA.of_int (result_sign lsl (pw - 1))  (* zero *)
      else
        ZA.of_int ((result_sign lsl (pw - 1)) lor mi)
    end else begin
      (* Normal *)
      let sig_q = QA.sub (QA.div abs_q !pow2) QA.one in  (* in [0, 1) *)
      let scaled = QA.mul sig_q (QA.of_bigint (ZA.shift_left ZA.one mw)) in
      let m_floor = QA.to_bigint scaled in
      let m_frac = QA.sub scaled (QA.of_bigint m_floor) in
      let half = QA.make ZA.one (ZA.of_int 2) in
      let cmp = QA.compare m_frac half in
      let round_up = match rm_int with
        | 0 -> cmp > 0 || (cmp = 0 && ZA.is_odd m_floor)
        | 1 -> cmp >= 0
        | 2 -> result_sign = 0 && QA.sign m_frac <> 0
        | 3 -> result_sign = 1 && QA.sign m_frac <> 0
        | _ -> false
      in
      let m = if round_up then ZA.add m_floor ZA.one else m_floor in
      let mi = ZA.to_int m in
      if mi >= (1 lsl mw) then
        (* Significand overflow — increment exponent *)
        let new_biased = biased_exp + 1 in
        if new_biased >= max_exp then
          ZA.of_int ((result_sign lsl (pw - 1)) lor (max_exp lsl mw))  (* inf *)
        else
          ZA.of_int ((result_sign lsl (pw - 1)) lor (new_biased lsl mw))
      else
        ZA.of_int ((result_sign lsl (pw - 1)) lor (biased_exp lsl mw) lor mi)
    end

let int_to_float mw ew rm_int v =
  round_q_to_float mw ew rm_int (QA.of_int v)

(* Convert packed float to rational (reuse from oracle_rem) *)
let float_to_q mw ew v =
  let bias = (1 lsl (ew - 1)) - 1 in
  let max_exp = (1 lsl ew) - 1 in
  let pw = 1 + ew + mw in
  let sign = (v lsr (pw - 1)) land 1 in
  let exp_bits = (v lsr mw) land max_exp in
  let sig_bits = v land ((1 lsl mw) - 1) in
  if exp_bits = max_exp then None  (* NaN or Inf *)
  else if exp_bits = 0 && sig_bits = 0 then Some QA.zero
  else
    let m, e =
      if exp_bits = 0 then (ZA.of_int sig_bits, 1 - bias - mw)
      else (ZA.of_int ((1 lsl mw) + sig_bits), exp_bits - bias - mw) in
    let scale =
      if e >= 0 then QA.of_bigint (ZA.shift_left ZA.one e)
      else QA.make ZA.one (ZA.shift_left ZA.one (-e)) in
    let r = QA.mul (QA.of_bigint m) scale in
    Some (if sign = 1 then QA.neg r else r)

(* Round rational to integer per rounding mode *)
let round_q_to_int rm_int q =
  if QA.sign q = 0 then ZA.zero
  else
    (* floor and ceil *)
    let num = QA.num q and den = QA.den q in
    let fl = ZA.fdiv num den in  (* floor: round toward -inf *)
    let ce = if ZA.equal (ZA.mul fl den) num then fl else ZA.add fl ZA.one in  (* ceil *)
    let frac = QA.sub q (QA.of_bigint fl) in  (* q - floor(q), in [0, 1) *)
    let half = QA.make ZA.one (ZA.of_int 2) in
    let cmp = QA.compare frac half in
    match rm_int with
    | 0 -> (* RNE: nearest, ties to even *)
      if cmp < 0 then fl
      else if cmp > 0 then ce
      else (if ZA.is_even fl then fl else ce)
    | 1 -> (* RNA: nearest, ties away from zero *)
      if cmp < 0 then fl
      else if cmp > 0 then ce
      else (if QA.sign q > 0 then ce else fl)  (* away from zero *)
    | 2 -> fl |> fun _ -> ce |> fun _ ->  (* RTP: toward +inf = ceil *)
      ce
    | 3 -> (* RTN: toward -inf = floor *)
      fl
    | _ -> (* RTZ: toward zero *)
      if QA.sign q > 0 then fl else ce

let float_to_uint mw ew rm_int target_width v =
  let pw = 1 + ew + mw in
  let max_exp = (1 lsl ew) - 1 in
  let is_nan = ((v lsr mw) land max_exp) = max_exp && (v land ((1 lsl mw) - 1)) <> 0 in
  let is_inf = ((v lsr mw) land max_exp) = max_exp && (v land ((1 lsl mw) - 1)) = 0 in
  if is_nan || is_inf then ZA.zero  (* undefined — symfpu returns undefValue=0 *)
  else match float_to_q mw ew v with
  | None -> ZA.zero
  | Some q ->
    let n = round_q_to_int rm_int q in
    let max_val = ZA.sub (ZA.shift_left ZA.one target_width) ZA.one in
    if ZA.sign n < 0 || ZA.compare n max_val > 0 then ZA.zero  (* out of range *)
    else n

let float_to_sint mw ew rm_int target_width v =
  let pw = 1 + ew + mw in
  let max_exp = (1 lsl ew) - 1 in
  let is_nan = ((v lsr mw) land max_exp) = max_exp && (v land ((1 lsl mw) - 1)) <> 0 in
  let is_inf = ((v lsr mw) land max_exp) = max_exp && (v land ((1 lsl mw) - 1)) = 0 in
  if is_nan || is_inf then ZA.zero
  else match float_to_q mw ew v with
  | None -> ZA.zero
  | Some q ->
    let n = round_q_to_int rm_int q in
    let min_val = ZA.neg (ZA.shift_left ZA.one (target_width - 1)) in
    let max_val = ZA.sub (ZA.shift_left ZA.one (target_width - 1)) ZA.one in
    if ZA.compare n min_val < 0 || ZA.compare n max_val > 0 then ZA.zero
    else n

let () =
  let mw = int_of_string Sys.argv.(1) in
  let ew = int_of_string Sys.argv.(2) in
  let op = Sys.argv.(3) in
  let rm_int = if Array.length Sys.argv > 4 then int_of_string Sys.argv.(4) else -1 in
  let packed_width = 1 + ew + mw in
  let num_values = 1 lsl packed_width in
  let zmw = z_of_int mw in
  let zew = z_of_int ew in
  let buf = Bytes.create 2 in
  let out_val v = Bytes.set_uint16_le buf 0 v; output_bytes stdout buf in
  let out_signed v = Bytes.set_int16_le buf 0 v; output_bytes stdout buf in
  let za i = z_of_int i in
  let zrm = z_of_int rm_int in
  match op with
  | "roundtrip" ->
    for a = 0 to num_values - 1 do out_val (int_of_z (oracle_roundtrip zmw zew (za a))) done
  | "neg" ->
    for a = 0 to num_values - 1 do out_val (int_of_z (oracle_neg zmw zew (za a))) done
  | "abs" ->
    for a = 0 to num_values - 1 do out_val (int_of_z (oracle_abs zmw zew (za a))) done
  | "sqrt" ->
    for a = 0 to num_values - 1 do out_val (int_of_z (oracle_sqrt zmw zew zrm (za a))) done
  | "rti" ->
    for a = 0 to num_values - 1 do out_val (int_of_z (oracle_rti zmw zew zrm (za a))) done
  | "compare" ->
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        out_signed (int_of_z (oracle_compare zmw zew (za a) (za b)))
      done done
  | "max" ->
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        out_val (int_of_z (oracle_max zmw zew (za a) (za b)))
      done done
  | "min" ->
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        out_val (int_of_z (oracle_min zmw zew (za a) (za b)))
      done done
  | "rem" ->
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        out_val (int_of_z (oracle_rem zmw zew (za a) (za b)))
      done done
  | "add" | "mul" | "div" ->
    let f = match op with
      | "add" -> oracle_add zmw zew | "mul" -> oracle_mul zmw zew | _ -> oracle_div zmw zew in
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do out_val (int_of_z (f zrm (za a) (za b))) done done
  | "fma" ->
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        for c = 0 to num_values - 1 do
          out_val (int_of_z (oracle_fma zmw zew zrm (za a) (za b) (za c)))
        done done done
  | "f2f_widen" ->
    (* Widen to (ew+1, sw*2) and narrow back — should be identity for non-NaN *)
    for a = 0 to num_values - 1 do out_val (int_of_z (oracle_roundtrip zmw zew (za a))) done
  | "fmaBroken" ->
    (* Use correct fma as reference — differences are the bugs *)
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        for c = 0 to num_values - 1 do
          out_val (int_of_z (oracle_fma zmw zew zrm (za a) (za b) (za c)))
        done done done
  | "ubv2f" ->
    (* Convert pw-bit unsigned integer to float, rounded per rm *)
    for a = 0 to num_values - 1 do
      out_val (int_of_z (int_to_float mw ew rm_int a))
    done
  | "sbv2f" ->
    (* Convert pw-bit signed integer (2's complement) to float *)
    for a = 0 to num_values - 1 do
      let signed_a = if a >= (1 lsl (packed_width - 1)) then a - (1 lsl packed_width) else a in
      out_val (int_of_z (int_to_float mw ew rm_int signed_a))
    done
  | "f2ubv" ->
    (* Convert float to pw-bit unsigned integer, rounded per rm *)
    for a = 0 to num_values - 1 do
      out_val (int_of_z (float_to_uint mw ew rm_int packed_width a))
    done
  | "f2sbv" ->
    (* Convert float to pw-bit signed integer, rounded per rm *)
    let r = float_to_sint mw ew rm_int packed_width in
    for a = 0 to num_values - 1 do
      let sv = int_of_z (r a) in
      (* Output as unsigned 2's complement *)
      let uv = if sv < 0 then sv + (1 lsl packed_width) else sv in
      out_val uv
    done
  | _ -> Printf.eprintf "Unknown op: %s\n" op; exit 1
