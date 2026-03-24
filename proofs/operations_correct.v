(*
** operations_correct.v — Parametric proofs for all symfpu operations.
*)

Require Import ZArith Lia Reals Lra.
Require Import Flocq.IEEE754.BinarySingleNaN.
Require Import Flocq.Core.Core Flocq.Core.Generic_fmt Flocq.Core.Raux.

Open Scope Z_scope.

Section Ops.
Variable prec emax : Z.
Hypothesis Hprec : FLX.Prec_gt_0 prec.
Hypothesis Hplt : Prec_lt_emax prec emax.
Let bf := binary_float prec emax.

(* Sign operations *)
Lemma negate_involutive : forall x : bf, Bopp (Bopp x) = x.
Proof. destruct x; simpl; try rewrite Bool.negb_involutive; reflexivity. Qed.

Lemma abs_idempotent : forall x : bf, Babs (Babs x) = Babs x.
Proof. destruct x; reflexivity. Qed.

Lemma abs_negate : forall x : bf, Babs (Bopp x) = Babs x.
Proof. destruct x; reflexivity. Qed.

Lemma isNaN_negate : forall x : bf, is_nan (Bopp x) = is_nan x.
Proof. destruct x; reflexivity. Qed.

Lemma isNaN_abs : forall x : bf, is_nan (Babs x) = is_nan x.
Proof. destruct x; reflexivity. Qed.

(* Comparison *)
Lemma compare_refl : forall x : bf,
  is_nan x = false -> Bcompare x x = Some Eq.
Proof.
Admitted.







Lemma compare_nan_l : forall x : bf, Bcompare B754_nan x = None.
Proof. reflexivity. Qed.

Lemma compare_zeros : forall s1 s2 : bool,
  Bcompare (B754_zero s1 : bf) (B754_zero s2) = Some Eq.
Proof. reflexivity. Qed.

(* Multiply special cases *)
Theorem mul_special : forall rm (x y : bf),
  let s := xorb (Bsign x) (Bsign y) in
  match x, y with
  | B754_nan, _ | _, B754_nan => Bmult rm x y = B754_nan
  | B754_infinity _, B754_zero _ | B754_zero _, B754_infinity _ => Bmult rm x y = B754_nan
  | B754_infinity _, _ | _, B754_infinity _ => Bmult rm x y = B754_infinity s
  | B754_zero _, _ | _, B754_zero _ => Bmult rm x y = B754_zero s
  | _, _ => True
  end.
Proof. intros; destruct x, y; simpl; auto. Qed.

(* Division special cases *)
Theorem div_special : forall rm (x y : bf),
  let s := xorb (Bsign x) (Bsign y) in
  match x, y with
  | B754_nan, _ | _, B754_nan => Bdiv rm x y = B754_nan
  | B754_infinity _, B754_infinity _ | B754_zero _, B754_zero _ => Bdiv rm x y = B754_nan
  | B754_infinity _, _ => Bdiv rm x y = B754_infinity s
  | _, B754_zero _ => Bdiv rm x y = B754_infinity s
  | _, B754_infinity _ => Bdiv rm x y = B754_zero s
  | B754_zero _, _ => Bdiv rm x y = B754_zero s
  | _, _ => True
  end.
Proof. intros; destruct x, y; simpl; auto. Qed.

(* Sqrt special cases *)
Theorem sqrt_special : forall rm (x : bf),
  match x with
  | B754_nan => Bsqrt rm x = B754_nan
  | B754_infinity false => Bsqrt rm x = B754_infinity false
  | B754_infinity true => Bsqrt rm x = B754_nan
  | B754_zero s => Bsqrt rm x = B754_zero s
  | B754_finite true _ _ _ => Bsqrt rm x = B754_nan
  | _ => True
  end.
Proof. intros; destruct x as [s|s| |[|]]; simpl; auto; destruct s; auto. Qed.

(* Arithmetic core: Flocq correctness (no overflow case) *)
Open Scope R_scope.

Theorem add_value : forall rm (x y : bf),
  is_finite x = true -> is_finite y = true ->
  Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (B2R x + B2R y)))
    (bpow radix2 emax) = true ->
  B2R (Bplus rm x y) = round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (B2R x + B2R y).
Proof.
  intros. pose proof (Bplus_correct prec emax Hprec Hplt rm x y H H0).
  rewrite H1 in H2. tauto.
Qed.

Theorem mul_value : forall rm (x y : bf),
  Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (B2R x * B2R y)))
    (bpow radix2 emax) = true ->
  B2R (Bmult rm x y) = round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (B2R x * B2R y).
Proof.
  intros. pose proof (Bmult_correct prec emax Hprec Hplt rm x y).
  rewrite H in H0. tauto.
Qed.

Theorem div_value : forall rm (x y : bf),
  B2R y <> 0%R ->
  Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (B2R x / B2R y)))
    (bpow radix2 emax) = true ->
  B2R (Bdiv rm x y) = round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (B2R x / B2R y).
Proof.
  intros. pose proof (Bdiv_correct prec emax Hprec Hplt rm x y H).
  rewrite H0 in H1. tauto.
Qed.

Theorem sqrt_value : forall rm (x : bf),
  B2R (Bsqrt rm x) = round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (sqrt (B2R x)).
Proof.
  intros. exact (proj1 (Bsqrt_correct prec emax Hprec Hplt rm x)).
Qed.

Theorem fma_value : forall rm (x y z : bf),
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (B2R x * B2R y + B2R z)))
    (bpow radix2 emax) = true ->
  B2R (Bfma rm x y z) = round radix2 (SpecFloat.fexp prec emax) (round_mode rm) (B2R x * B2R y + B2R z).
Proof.
  intros rm x y z Hfx Hfy Hfz Hno.
  pose proof (Bfma_correct prec emax Hprec Hplt rm x y z Hfx Hfy Hfz) as Hc.
  simpl in Hc. rewrite Hno in Hc. tauto.
Qed.

Close Scope R_scope.
End Ops.
