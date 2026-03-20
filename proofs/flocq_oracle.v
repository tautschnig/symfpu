(*
** flocq_oracle.v
**
** Uses Flocq as a trusted IEEE 754 oracle.
*)

Require Import ZArith.
Require Import Lia.
Require Import Flocq.IEEE754.Binary.
Require Import Flocq.IEEE754.BinarySingleNaN.
Require Import Flocq.IEEE754.Bits.

Open Scope Z_scope.

(* Canonical NaN — defined outside any section to avoid implicit arg issues *)
Definition make_nan (p e : Z) (Hp : 1 < p) : Binary.binary_float p e.
Proof.
  apply (@Binary.B754_nan p e false 1).
  unfold nan_pl. apply Z.ltb_lt. simpl.
  assert (2 <= p) by lia.
  assert (2^2 <= 2^p) by (apply Z.pow_le_mono_r; lia).
  simpl in *. lia.
Defined.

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

Definition unpack (z : Z) : bsn := B2BSN prec emax (unpack_bin z).

Definition bsn_to_bin (x : bsn) : bf :=
  match BinarySingleNaN.is_nan x as b return (BinarySingleNaN.is_nan x = b -> bf) with
  | false => fun H => BSN2B' prec emax x H
  | true => fun _ => make_nan prec emax Hp1
  end eq_refl.

Definition pack (x : bsn) : Z := pack_bin (bsn_to_bin x).

Definition rm_of_int (i : Z) : mode :=
  match i with
  | 0 => mode_NE | 1 => mode_NA | 2 => mode_UP
  | 3 => mode_DN | 4 => mode_ZR | _ => mode_NE
  end.

Definition oracle_add (rm a b : Z) : Z :=
  pack (BinarySingleNaN.Bplus (rm_of_int rm) (unpack a) (unpack b)).
Definition oracle_mul (rm a b : Z) : Z :=
  pack (BinarySingleNaN.Bmult (rm_of_int rm) (unpack a) (unpack b)).
Definition oracle_div (rm a b : Z) : Z :=
  pack (BinarySingleNaN.Bdiv (rm_of_int rm) (unpack a) (unpack b)).
Definition oracle_sqrt (rm a : Z) : Z :=
  pack (BinarySingleNaN.Bsqrt (rm_of_int rm) (unpack a)).
Definition oracle_fma (rm a b c : Z) : Z :=
  pack (BinarySingleNaN.Bfma (rm_of_int rm) (unpack a) (unpack b) (unpack c)).
Definition oracle_neg (a : Z) : Z := pack (BinarySingleNaN.Bopp (unpack a)).
Definition oracle_abs (a : Z) : Z := pack (BinarySingleNaN.Babs (unpack a)).
Definition oracle_roundtrip (a : Z) : Z := pack_bin (unpack_bin a).

End Oracle.

(* Format (3,6): mw=2, ew=3, prec=3, emax=4, 6-bit, 64 values *)
Lemma mw2p : 0 < 2. lia. Qed.
Lemma ew3p : 0 < 3. lia. Qed.
Lemma p31 : 1 < 2+1. lia. Qed.
Lemma p3g : FLX.Prec_gt_0 (2+1). Proof. unfold FLX.Prec_gt_0. lia. Qed.
Lemma p3l : Prec_lt_emax (2+1) (2^(3-1)). Proof. unfold Prec_lt_emax. simpl. lia. Qed.

Definition add23 := oracle_add 2 3 mw2p ew3p p31 p3g p3l.
Definition mul23 := oracle_mul 2 3 mw2p ew3p p31 p3g p3l.
Definition div23 := oracle_div 2 3 mw2p ew3p p31 p3g p3l.
Definition sqrt23 := oracle_sqrt 2 3 mw2p ew3p p31 p3g p3l.
Definition rt23 := oracle_roundtrip 2 3 mw2p ew3p p3l.

Eval vm_compute in (rt23 0).
Eval vm_compute in (rt23 42).
Eval vm_compute in (add23 0 0 0).
Eval vm_compute in (add23 0 12 13).
Eval vm_compute in (mul23 0 12 13).

Require Import ExtrOcamlBasic.
Require Import ExtrOcamlZBigInt.
Extraction Language OCaml.
Extraction "flocq_extracted"
  oracle_add oracle_mul oracle_div oracle_sqrt oracle_fma
  oracle_neg oracle_abs oracle_roundtrip.
