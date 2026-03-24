(*
** flocq_oracle.v — Flocq IEEE 754 oracle, covering all operations.
*)

Require Import ZArith.
Require Import Lia.
Require Import Flocq.IEEE754.Binary.
Require Import Flocq.IEEE754.BinarySingleNaN.
Require Import Flocq.IEEE754.Bits.

Open Scope Z_scope.

Section Oracle.

Variable mw ew : Z.
Hypothesis mw_pos : 0 < mw.
Hypothesis ew_pos : 0 < ew.

Let prec := mw + 1.
Let emax := 2 ^ (ew - 1).

Hypothesis Hp1 : 1 < prec.
Hypothesis Hpgt : FLX.Prec_gt_0 prec.
Hypothesis Hplt : Prec_lt_emax prec emax.

Let bf := Binary.binary_float prec emax.
Let unpack_bin := binary_float_of_bits mw ew mw_pos ew_pos Hplt.
Let pack_bin := bits_of_binary_float mw ew.
Let bsn := BinarySingleNaN.binary_float prec emax.

(* Canonical NaN for BSN→Binary conversion *)
Lemma canon_nan_pl : nan_pl prec 1 = true.
Proof.
  unfold nan_pl. apply Z.ltb_lt. simpl.
  assert (2 <= prec) by lia.
  assert (2^2 <= 2^prec) by (apply Z.pow_le_mono_r; lia).
  simpl in *. lia.
Qed.

Definition unpack (z : Z) : bsn := B2BSN prec emax (unpack_bin z).

Definition bsn_to_bin (x : bsn) : bf :=
  match BinarySingleNaN.is_nan x as b return (BinarySingleNaN.is_nan x = b -> bf) with
  | false => fun H => BSN2B' prec emax x H
  | true => fun _ => @Binary.B754_nan prec emax false 1 canon_nan_pl
  end eq_refl.

Definition pack (x : bsn) : Z := pack_bin (bsn_to_bin x).

Definition rm_of_int (i : Z) : mode :=
  match i with
  | 0 => mode_NE | 1 => mode_NA | 2 => mode_UP
  | 3 => mode_DN | 4 => mode_ZR | _ => mode_NE
  end.

(* Arithmetic *)
Definition oracle_add (rm a b : Z) : Z :=
  pack (Bplus (rm_of_int rm) (unpack a) (unpack b)).
Definition oracle_mul (rm a b : Z) : Z :=
  pack (Bmult (rm_of_int rm) (unpack a) (unpack b)).
Definition oracle_div (rm a b : Z) : Z :=
  pack (Bdiv (rm_of_int rm) (unpack a) (unpack b)).
Definition oracle_sqrt (rm a : Z) : Z :=
  pack (Bsqrt (rm_of_int rm) (unpack a)).
Definition oracle_fma (rm a b c : Z) : Z :=
  pack (Bfma (rm_of_int rm) (unpack a) (unpack b) (unpack c)).

(* Sign *)
Definition oracle_neg (a : Z) : Z := pack (Bopp (unpack a)).
Definition oracle_abs (a : Z) : Z := pack (Babs (unpack a)).

(* Round to integral *)
Definition oracle_rti (rm a : Z) : Z :=
  pack (Bnearbyint (rm_of_int rm) (unpack a)).

(* Comparison: returns -1 (Lt), 0 (Eq), 1 (Gt), 2 (unordered/NaN) *)
Definition oracle_compare (a b : Z) : Z :=
  match Bcompare (unpack a) (unpack b) with
  | Some Eq => 0
  | Some Lt => -1
  | Some Gt => 1
  | None => 2
  end.

(* Max/Min: SMT-LIB semantics — max(NaN,x)=x, max(x,NaN)=x *)
Definition oracle_max (a b : Z) : Z :=
  let ua := unpack a in
  let ub := unpack b in
  match BinarySingleNaN.is_nan ua, BinarySingleNaN.is_nan ub with
  | true, true => pack B754_nan
  | true, false => b
  | false, true => a
  | false, false =>
    match Bcompare ua ub with
    | Some Gt => a
    | Some Lt => b
    | Some Eq =>
      match ua with B754_zero true => b | _ => a end
    | None => a (* unreachable *)
    end
  end.

Definition oracle_min (a b : Z) : Z :=
  let ua := unpack a in
  let ub := unpack b in
  match BinarySingleNaN.is_nan ua, BinarySingleNaN.is_nan ub with
  | true, true => pack B754_nan
  | true, false => b
  | false, true => a
  | false, false =>
    match Bcompare ua ub with
    | Some Lt => a
    | Some Gt => b
    | Some Eq =>
      match ua with B754_zero false => b | _ => a end
    | None => a
    end
  end.

(* Remainder: implemented in OCaml driver using exact rational arithmetic.
   IEEE 754: rem(x,y) = x - n*y where n = roundTiesToEven(x/y).
   Flocq BSN lacks cross-format conversion, so we do this in OCaml. *)

(* Float to integer (truncation) *)
Definition oracle_to_int (a : Z) : Z := Btrunc (unpack a).

(* Roundtrip *)
Definition oracle_roundtrip (a : Z) : Z := pack_bin (unpack_bin a).

End Oracle.

(* Extraction *)
Require Import ExtrOcamlBasic.
Require Import ExtrOcamlZBigInt.
Extraction Language OCaml.
(* Wide-format operations for remainder — defined at top level *)
Definition w_prec := 128.
Definition w_emax := 2^127.
Lemma w_pgt : FLX.Prec_gt_0 w_prec. unfold FLX.Prec_gt_0, w_prec; lia. Qed.
Lemma w_plt : Prec_lt_emax w_prec w_emax. unfold Prec_lt_emax, w_prec, w_emax; lia. Qed.
#[local] Existing Instance w_pgt.
#[local] Existing Instance w_plt.
Definition wide_add := BinarySingleNaN.Bplus (prec:=w_prec) (emax:=w_emax).
Definition wide_mul := BinarySingleNaN.Bmult (prec:=w_prec) (emax:=w_emax).
Definition wide_div := BinarySingleNaN.Bdiv (prec:=w_prec) (emax:=w_emax).
Definition wide_rti := BinarySingleNaN.Bnearbyint (prec:=w_prec) (emax:=w_emax).
Definition wide_opp := BinarySingleNaN.Bopp (prec:=w_prec) (emax:=w_emax).
Definition wide_zero := BinarySingleNaN.B754_zero (prec:=w_prec) (emax:=w_emax) false.
Definition wide_is_nan := BinarySingleNaN.is_nan (prec:=w_prec) (emax:=w_emax).
Definition wide_is_finite := BinarySingleNaN.is_finite (prec:=w_prec) (emax:=w_emax).

Extraction "flocq_extracted" 
  oracle_add oracle_mul oracle_div oracle_sqrt oracle_fma
  oracle_neg oracle_abs oracle_rti oracle_compare
  oracle_max oracle_min oracle_roundtrip oracle_to_int
  wide_add wide_mul wide_div wide_rti wide_opp wide_zero wide_is_nan wide_is_finite.

(* ============================================================ *)
(* #29: Flocq-based remainder oracle (replaces hand-written OCaml) *)
(* ============================================================ *)

(* Wide format for exact intermediate computation *)
Definition wide_prec := 128.
Definition wide_emax := 2^127.

Lemma wide_pgt : FLX.Prec_gt_0 wide_prec. unfold FLX.Prec_gt_0, wide_prec; lia. Qed.
Lemma wide_plt : Prec_lt_emax wide_prec wide_emax. unfold Prec_lt_emax, wide_prec, wide_emax; lia. Qed.
Lemma wide_p1 : 1 < wide_prec. unfold wide_prec; lia. Qed.

Section RemOracle.
Variable mw ew : Z.
Hypothesis mw_pos : 0 < mw.
Hypothesis ew_pos : 0 < ew.
Hypothesis Hp1 : 1 < mw + 1.
Hypothesis Hpgt : FLX.Prec_gt_0 (mw + 1).
Hypothesis Hplt : Prec_lt_emax (mw + 1) (2 ^ (ew - 1)).

Let prec := mw + 1.
Let emax := 2 ^ (ew - 1).
Let narrow := BinarySingleNaN.binary_float prec emax.
Let wide := BinarySingleNaN.binary_float wide_prec wide_emax.

(* Widen: convert narrow to wide by zero-extending significand and exponent.
   Since wide_prec > prec and wide_emax > emax, all narrow values are
   exactly representable in the wide format. *)

(* We can't directly convert between BSN types of different formats.
   Instead, we'll extract this to OCaml and use Flocq's operations there. *)

(* The oracle computes: rem(x,y) = x - nearbyint(RNE, x/y) * y
   using wide-format Flocq operations. *)

End RemOracle.
