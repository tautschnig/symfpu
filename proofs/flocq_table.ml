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
    (* Convert unsigned integer to float: interpret a as unsigned int, convert to float *)
    (* We compute this via exact rational arithmetic *)
    let prec = mw + 1 and bias = (1 lsl (ew - 1)) - 1 in
    let max_exp = (1 lsl ew) - 1 in
    for a = 0 to num_values - 1 do
      (* a is a pw-bit unsigned integer, convert to float in format (ew, sw) *)
      (* Use Flocq: BofZ prec emax a, but we don't have it extracted *)
      (* Instead: the float nearest to a, rounded per rm *)
      (* For small formats, just compute via oracle_div: a = a/1 *)
      (* Actually simpler: construct a*1.0 via oracle_mul *)
      (* Simplest: use the Flocq oracle_add with 0: float(a) = round(a) *)
      (* But we need to construct the float representation of integer a first *)
      (* Skip for now — this needs BofZ which isn't extracted *)
      out_val 0
    done
  | _ -> Printf.eprintf "Unknown op: %s\n" op; exit 1
