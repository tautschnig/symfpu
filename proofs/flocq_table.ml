(* flocq_table.ml — Binary output of Flocq oracle results *)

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
      done
    done
  | "max" ->
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        out_val (int_of_z (oracle_max zmw zew (za a) (za b)))
      done
    done
  | "min" ->
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        out_val (int_of_z (oracle_min zmw zew (za a) (za b)))
      done
    done
  | "add" | "mul" | "div" ->
    let f = match op with
      | "add" -> oracle_add zmw zew
      | "mul" -> oracle_mul zmw zew
      | _ -> oracle_div zmw zew in
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        out_val (int_of_z (f zrm (za a) (za b)))
      done
    done
  | "fma" ->
    for a = 0 to num_values - 1 do
      for b = 0 to num_values - 1 do
        for c = 0 to num_values - 1 do
          out_val (int_of_z (oracle_fma zmw zew zrm (za a) (za b) (za c)))
        done
      done
    done
  | _ -> Printf.eprintf "Unknown op: %s\n" op; exit 1
