(* flocq_table.ml — Fast binary output of Flocq oracle results *)

open Flocq_extracted

let z_of_int = Big_int_Z.big_int_of_int
let int_of_z = Big_int_Z.int_of_big_int

let () =
  let mw = int_of_string Sys.argv.(1) in
  let ew = int_of_string Sys.argv.(2) in
  let op = Sys.argv.(3) in
  let rm_int = if Array.length Sys.argv > 4 then int_of_string Sys.argv.(4) else -1 in
  let packed_width = 1 + ew + mw in
  let num_values = 1 lsl packed_width in
  let zmw = z_of_int mw in
  let zew = z_of_int ew in
  let add = oracle_add zmw zew in
  let mul = oracle_mul zmw zew in
  let div = oracle_div zmw zew in
  let sqrt = oracle_sqrt zmw zew in
  let neg = oracle_neg zmw zew in
  let abs_ = oracle_abs zmw zew in
  let rt = oracle_roundtrip zmw zew in
  let buf = Bytes.create 2 in
  let out_val v =
    (* Write as 16-bit little-endian *)
    Bytes.set_uint16_le buf 0 v;
    output_bytes stdout buf
  in
  match op with
  | "roundtrip" ->
    for a = 0 to num_values - 1 do out_val (int_of_z (rt (z_of_int a))) done
  | "neg" ->
    for a = 0 to num_values - 1 do out_val (int_of_z (neg (z_of_int a))) done
  | "abs" ->
    for a = 0 to num_values - 1 do out_val (int_of_z (abs_ (z_of_int a))) done
  | "sqrt" ->
    assert (rm_int >= 0);
    let zrm = z_of_int rm_int in
    for a = 0 to num_values - 1 do
      out_val (int_of_z (sqrt zrm (z_of_int a)))
    done
  | "add" | "mul" | "div" ->
    assert (rm_int >= 0);
    let f = match op with "add" -> add | "mul" -> mul | _ -> div in
    let zrm = z_of_int rm_int in
    for a = 0 to num_values - 1 do
      if a mod 1000 = 0 then
        Printf.eprintf "\r%s rm=%d: %d/%d (%.1f%%)" op rm_int a num_values
          (100.0 *. float_of_int a /. float_of_int num_values);
      for b = 0 to num_values - 1 do
        out_val (int_of_z (f zrm (z_of_int a) (z_of_int b)))
      done
    done;
    Printf.eprintf "\r%s rm=%d: done                    \n" op rm_int
  | _ -> Printf.eprintf "Unknown op: %s\n" op; exit 1
