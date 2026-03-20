(*
** rounder_correct.v
**
** Proof that symfpu's guard/sticky rounding matches IEEE 754.
*)

Require Import ZArith Lia Reals.
Require Import Flocq.Core.Core Flocq.Core.FLT Flocq.Core.Generic_fmt.
Require Import Flocq.Core.Raux Flocq.Core.Float_prop Flocq.Core.Digits.
Require Import Flocq.IEEE754.BinarySingleNaN.

Open Scope Z_scope.

(* Guard/sticky extraction *)
Definition guard_bit (m k : Z) : bool := Z.testbit m (k - 1).
Definition sticky_bit (m k : Z) : bool := negb (m mod 2^(k-1) =? 0).
Definition lsb_even (m k : Z) : bool := negb (Z.testbit (m / 2^k) 0).

(* Symfpu's rounding decision *)
Definition round_up (rm : mode) (sign : bool) (even_bit guard sticky : bool) : bool :=
  match rm with
  | mode_NE => guard && (sticky || negb even_bit)
  | mode_NA => guard
  | mode_UP => negb sign && (guard || sticky)
  | mode_DN => sign && (guard || sticky)
  | mode_ZR => false
  end.

Definition bv_round (rm : mode) (sign : bool) (m k : Z) : Z :=
  let q := m / 2^k in
  if round_up rm sign (lsb_even m k) (guard_bit m k) (sticky_bit m k)
  then q + 1 else q.

(* ============================================================ *)
(* Remainder classification lemmas                               *)
(* ============================================================ *)

Lemma remainder_lt_half : forall m k,
  0 <= m -> 1 <= k ->
  guard_bit m k = false ->
  m mod 2^k < 2^(k-1).
Proof.
  intros m k Hm Hk Hg.
  assert (Hpk1 : 0 < 2^(k-1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hk2 : 2^k = 2 * 2^(k-1))
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold guard_bit in Hg.
  pose proof (Z.testbit_spec' m (k-1) ltac:(lia)) as Htb.
  rewrite Hg in Htb; simpl in Htb.
  (* (m / 2^(k-1)) mod 2 = 0 *)
  symmetry in Htb. apply Z.mod_divide in Htb; [|lia].
  destruct Htb as [q Hq].
  pose proof (Z.div_mod m (2^(k-1)) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound m (2^(k-1)) ltac:(lia)) as [Hlo Hhi].
  rewrite Hk2.
  (* m = 2*q * 2^(k-1) + m mod 2^(k-1) *)
  assert (Hm_eq : m = m mod 2^(k-1) + q * (2 * 2^(k-1)))
    by (rewrite Hq in Hdm; lia).
  rewrite Hm_eq, Z_mod_plus_full; rewrite Z.mod_small; lia.
Qed.

Lemma remainder_eq_half : forall m k,
  0 <= m -> 1 <= k ->
  guard_bit m k = true -> sticky_bit m k = false ->
  m mod 2^k = 2^(k-1).
Proof.
  intros m k Hm Hk Hg Hs.
  assert (Hpk1 : 0 < 2^(k-1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hk2 : 2^k = 2 * 2^(k-1))
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold guard_bit in Hg; unfold sticky_bit in Hs.
  apply Bool.negb_false_iff in Hs; apply Z.eqb_eq in Hs.
  pose proof (Z.testbit_spec' m (k-1) ltac:(lia)) as Htb.
  rewrite Hg in Htb; simpl in Htb.
  (* (m / 2^(k-1)) mod 2 = 1, m mod 2^(k-1) = 0 *)
  rewrite Z.mod_divide in Hs by lia. destruct Hs as [c Hc].
  rewrite Hc in Htb |- *.
  rewrite Z.div_mul in Htb by lia.
  (* c mod 2 = 1 *)
  pose proof (Z.div_mod c 2 ltac:(lia)) as Hcd.
  rewrite Hk2.
  assert (Hm_eq : c * 2^(k-1) = 2^(k-1) + (c/2) * (2 * 2^(k-1))).
  { rewrite Hcd at 1. rewrite Htb. lia. }
  rewrite Hm_eq, Z_mod_plus_full; rewrite Z.mod_small; lia.
Qed.

Lemma remainder_gt_half : forall m k,
  0 <= m -> 1 <= k ->
  guard_bit m k = true -> sticky_bit m k = true ->
  m mod 2^k > 2^(k-1).
Proof.
  intros m k Hm Hk Hg Hs.
  assert (Hpk1 : 0 < 2^(k-1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hk2 : 2^k = 2 * 2^(k-1))
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold guard_bit in Hg; unfold sticky_bit in Hs.
  apply Bool.negb_true_iff in Hs; apply Z.eqb_neq in Hs.
  pose proof (Z.testbit_spec' m (k-1) ltac:(lia)) as Htb.
  rewrite Hg in Htb; simpl in Htb.
  pose proof (Z.div_mod m (2^(k-1)) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound m (2^(k-1)) ltac:(lia)) as [Hs1 Hs2].
  pose proof (Z.div_mod (m / 2^(k-1)) 2 ltac:(lia)) as Hqd.
  rewrite Hk2.
  set (q := (m / 2^(k-1)) / 2).
  assert (Hm_eq : m = m mod 2^(k-1) + 2^(k-1) + q * (2 * 2^(k-1))).
  { pose proof (Hqd). rewrite Htb in H. fold q in H. lia. }
  rewrite Hm_eq, Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

(* ============================================================ *)
(* Round-to-nearest-even correctness                             *)
(* ============================================================ *)

Theorem bv_round_NE_correct : forall m k,
  0 <= m -> 1 <= k ->
  let q := m / 2^k in
  let r := m mod 2^k in
  let half := 2^(k-1) in
  let result := bv_round mode_NE false m k in
  (r < half -> result = q) /\
  (r > half -> result = q + 1) /\
  (r = half -> Z.even q = true -> result = q) /\
  (r = half -> Z.even q = false -> result = q + 1).
Proof.
  intros m k Hm Hk q r half result.
  unfold result, bv_round, round_up.
  set (g := guard_bit m k).
  set (s := sticky_bit m k).
  set (e := lsb_even m k).
  split; [|split; [|split]].
  - intros Hrlt.
    assert (g = false) by
      (destruct g eqn:E; auto;
       destruct s eqn:Es;
       [pose proof (remainder_gt_half m k Hm Hk E Es); unfold r, half in *; lia
       |pose proof (remainder_eq_half m k Hm Hk E Es); unfold r, half in *; lia]).
    rewrite H. reflexivity.
  - intros Hrgt.
    assert (g = true) by
      (destruct g eqn:E; auto;
       pose proof (remainder_lt_half m k Hm Hk E); unfold r, half in *; lia).
    assert (s = true) by
      (destruct s eqn:E2; auto;
       pose proof (remainder_eq_half m k Hm Hk H E2); unfold r, half in *; lia).
    rewrite H, H0. reflexivity.
  - intros Hreq Hqe.
    assert (g = true) by
      (destruct g eqn:E; auto;
       pose proof (remainder_lt_half m k Hm Hk E); unfold r, half in *; lia).
    assert (s = false) by
      (destruct s eqn:E2; auto;
       pose proof (remainder_gt_half m k Hm Hk H E2); unfold r, half in *; lia).
    assert (e = true) by
      (unfold e, lsb_even; fold q; destruct (Z.testbit q 0) eqn:Eb; simpl; auto; exfalso; rewrite Z.bit0_odd in Eb; rewrite <- Z.negb_even in Eb; rewrite Hqe in Eb; discriminate).
    rewrite H, H0, H1. reflexivity.
  - intros Hreq Hqo.
    assert (g = true) by
      (destruct g eqn:E; auto;
       pose proof (remainder_lt_half m k Hm Hk E); unfold r, half in *; lia).
    assert (s = false) by
      (destruct s eqn:E2; auto;
       pose proof (remainder_gt_half m k Hm Hk H E2); unfold r, half in *; lia).
    assert (e = false) by
      (unfold e, lsb_even; fold q; destruct (Z.testbit q 0) eqn:Eb; simpl; auto; exfalso; rewrite Z.bit0_odd in Eb; rewrite <- Z.negb_even in Eb; rewrite Hqo in Eb; discriminate).
    rewrite H, H0, H1. reflexivity.
Qed.

(* ============================================================ *)
(* Directed rounding modes                                       *)
(* ============================================================ *)

Theorem bv_round_RTZ : forall m k sign,
  bv_round mode_ZR sign m k = m / 2^k.
Proof. intros. unfold bv_round, round_up. reflexivity. Qed.

(* Helper: guard=0 and sticky=0 iff remainder is zero *)
Lemma guard_sticky_false_iff_mod_zero : forall m k,
  0 <= m -> 1 <= k ->
  guard_bit m k = false /\ sticky_bit m k = false <-> m mod 2^k = 0.
Proof.
  intros m k Hm Hk.
  assert (Hpk1 : 0 < 2^(k-1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpk : 0 < 2^k) by (apply Z.pow_pos_nonneg; lia).
  split.
  - intros [Hg Hs].
    (* guard=0 → r < 2^(k-1), sticky=0 → m mod 2^(k-1) = 0 *)
    unfold sticky_bit in Hs. apply Bool.negb_false_iff in Hs. apply Z.eqb_eq in Hs.
    pose proof (remainder_lt_half m k Hm Hk Hg).
    (* r < 2^(k-1) and r = g*2^(k-1) + 0 with g=0 → r = 0 *)
    unfold guard_bit in Hg.
    pose proof (Z.testbit_spec' m (k-1) ltac:(lia)) as Htb.
    rewrite Hg in Htb. simpl in Htb.
    symmetry in Htb.
    apply Z.mod_divide in Htb; [|lia]. destruct Htb as [q Hq].
    rewrite Z.mod_divide in Hs by lia. destruct Hs as [c Hc].
    (* m = c * 2^(k-1), m/2^(k-1) = c, c = q*2 *)
    (* m = q*2*2^(k-1) = q*2^k *)
    assert (Hk2 : 2^k = 2 * 2^(k-1))
      by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
    rewrite Hc. rewrite Hc, Z.div_mul in Hq by lia.
    (* c = q*2, m = q*2 * 2^(k-1) *)
    rewrite Hq. apply Z.mod_divide. { assert (0 < 2^k) by (apply Z.pow_pos_nonneg; lia). lia. } exists q. rewrite Hk2. lia.




  - intros Hr.
    (* m mod 2^k = 0 → 2^k | m → 2^(k-1) | m and (m/2^(k-1)) is even *)
    split.
    + unfold guard_bit.
      pose proof (Z.testbit_spec' m (k-1) ltac:(lia)) as Htb.
      destruct (Z.testbit m (k-1)) eqn:E; auto.
      (* If guard=1, then r >= 2^(k-1) > 0, contradicting r=0 *)
      exfalso. simpl in Htb.
      pose proof (Z.mod_pos_bound m (2^(k-1)) ltac:(lia)) as [_ Hhi].
      assert (Hk2 : 2^k = 2 * 2^(k-1))
        by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
      (* m mod 2^k = 0 but (m/2^(k-1)) mod 2 = 1 *)
      (* m = 2^(k-1) * (m/2^(k-1)) + m mod 2^(k-1) *)
      (* m mod (2*2^(k-1)) = ... *)
      pose proof (Z.div_mod m (2^(k-1)) ltac:(lia)) as Hdm.
      pose proof (Z.div_mod (m/2^(k-1)) 2 ltac:(lia)) as Hqd.
      rewrite <- Htb in Hqd.
      (* m = 2^(k-1)*(2*q+1) + m mod 2^(k-1) *)
      (* m mod 2^k = m mod (2*2^(k-1)) *)
      rewrite Hk2 in Hr.
      (* Need: m mod (2*2^(k-1)) ≠ 0 *)
      set (q := (m/2^(k-1))/2) in *.
      assert (m = m mod 2^(k-1) + 2^(k-1) + q * (2 * 2^(k-1)))
        by (rewrite Hqd in Hdm; fold q in Hdm; lia).
      rewrite H in Hr.
      rewrite Z_mod_plus_full in Hr.
      rewrite Z.mod_small in Hr. { pose proof (Z.pow_pos_nonneg 2 (k-1) ltac:(lia) ltac:(lia)). pose proof (Z.mod_pos_bound m (2^(k-1)) ltac:(lia)). lia. } pose proof (Z.mod_pos_bound m (2^(k-1)) ltac:(lia)). lia.
    + unfold sticky_bit.
      assert (m mod 2^(k-1) = 0).
      { apply Z.mod_divide; [lia|].
        apply Z.mod_divide in Hr; [|lia]. destruct Hr as [c Hc].
        exists (c * 2). rewrite Hc.
        assert (Hk2 : 2^k = 2 * 2^(k-1))
          by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
        lia. }
      rewrite H. reflexivity.
Qed.

(* ============================================================ *)
(* Directed rounding: RTP, RTN, RNA                              *)
(* ============================================================ *)

Theorem bv_round_RTP_pos : forall m k,
  0 <= m -> 1 <= k ->
  bv_round mode_UP false m k = if m mod 2^k =? 0 then m / 2^k else m / 2^k + 1.
Proof.
  intros m k Hm Hk.
  unfold bv_round, round_up. simpl.
  unfold guard_bit, sticky_bit.
  destruct (m mod 2^k =? 0) eqn:Er.
  - (* remainder = 0 *)
    apply Z.eqb_eq in Er.
    destruct (guard_sticky_false_iff_mod_zero m k Hm Hk) as [_ Hrev].
    destruct (Hrev Er) as [Hg Hs].
    unfold guard_bit in Hg. unfold sticky_bit in Hs.
    rewrite Hg, Hs. reflexivity.
  - (* remainder ≠ 0 *)
    apply Z.eqb_neq in Er.
    destruct (Z.testbit m (k-1)) eqn:Eg; simpl; auto.
    destruct (m mod 2^(k-1) =? 0) eqn:Es; simpl; auto.
    exfalso.
    assert (guard_bit m k = false) by (unfold guard_bit; rewrite Eg; auto).
    assert (sticky_bit m k = false) by (unfold sticky_bit; rewrite Es; auto).
    destruct (guard_sticky_false_iff_mod_zero m k Hm Hk) as [Hfwd _].
    specialize (Hfwd (conj H H0)). lia.
Qed.

Theorem bv_round_RTN_neg : forall m k,
  0 <= m -> 1 <= k ->
  bv_round mode_DN true m k = if m mod 2^k =? 0 then m / 2^k else m / 2^k + 1.
Proof.
  intros m k Hm Hk.
  unfold bv_round, round_up. simpl.
  unfold guard_bit, sticky_bit.
  destruct (m mod 2^k =? 0) eqn:Er.
  - apply Z.eqb_eq in Er.
    destruct (guard_sticky_false_iff_mod_zero m k Hm Hk) as [_ Hrev].
    destruct (Hrev Er) as [Hg Hs].
    unfold guard_bit in Hg. unfold sticky_bit in Hs.
    rewrite Hg, Hs. reflexivity.
  - apply Z.eqb_neq in Er.
    destruct (Z.testbit m (k-1)) eqn:Eg; simpl; auto.
    destruct (m mod 2^(k-1) =? 0) eqn:Es; simpl; auto.
    exfalso.
    assert (guard_bit m k = false) by (unfold guard_bit; rewrite Eg; auto).
    assert (sticky_bit m k = false) by (unfold sticky_bit; rewrite Es; auto).
    destruct (guard_sticky_false_iff_mod_zero m k Hm Hk) as [Hfwd _].
    specialize (Hfwd (conj H H0)). lia.
Qed.

Theorem bv_round_RNA : forall m k,
  0 <= m -> 1 <= k ->
  let q := m / 2^k in
  let r := m mod 2^k in
  bv_round mode_NA false m k = if 2^(k-1) <=? r then q + 1 else q.
Proof.
  intros m k Hm Hk q r.
  unfold bv_round, round_up. simpl.
  unfold guard_bit.
  destruct (Z.testbit m (k-1)) eqn:Eg; simpl.
  - (* guard=1 → r >= 2^(k-1) *)
    destruct (2^(k-1) <=? r) eqn:E; auto.
    exfalso. apply Z.leb_gt in E.
    assert (guard_bit m k = true) by (unfold guard_bit; rewrite Eg; auto).
    destruct (sticky_bit m k) eqn:Es.
    + pose proof (remainder_gt_half m k Hm Hk H Es). unfold r in E. lia.
    + pose proof (remainder_eq_half m k Hm Hk H Es). unfold r in E. lia.
  - (* guard=0 → r < 2^(k-1) *)
    destruct (2^(k-1) <=? r) eqn:E; auto.
    exfalso. apply Z.leb_le in E.
    assert (guard_bit m k = false) by (unfold guard_bit; rewrite Eg; auto).
    pose proof (remainder_lt_half m k Hm Hk H). unfold r in E. lia.
Qed.

(* ============================================================ *)
(* Bridge to Flocq: bv_round(NE) = Znearest                     *)
(* ============================================================ *)

Require Import Reals.
Require Import Flocq.Core.Raux.
Require Import Lra.

Theorem bv_round_eq_Znearest : forall (m k : Z),
  (0 <= m)%Z -> (1 <= k)%Z ->
  (bv_round mode_NE false m k)%Z =
  Znearest (fun n => negb (Z.even n)) (IZR m / IZR (2^k)).
Proof.
  intros m k Hm Hk.
  assert (Hpk : (0 < 2^k)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpk1 : (0 < 2^(k-1))%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpkr : (0 < IZR (2^k))%R) by (apply IZR_lt; lia).
  pose proof (bv_round_NE_correct m k Hm Hk) as [Hdown [Hup [Htie_even Htie_odd]]].
  set (q := (m / 2^k)%Z). set (r := (m mod 2^k)%Z). set (half := (2^(k-1))%Z).
  pose proof (Z.mod_pos_bound m (2^k) ltac:(lia)) as [Hrlo Hrhi].
  unfold Znearest.
  (* frac(IZR m / IZR(2^k)) = IZR r / IZR(2^k) *)
  rewrite Zfloor_div by lia.
  (* Compare IZR r / IZR(2^k) with /2 *)
  (* /2 = IZR half / IZR(2^k) since 2^k = 2*2^(k-1) *)
  assert (Hfrac : (IZR m / IZR (2 ^ k) - IZR (m / 2 ^ k) =
                   IZR r / IZR (2 ^ k))%R).
  { unfold r. 
    pose proof (Z.div_mod m (2^k) ltac:(lia)).
    replace (IZR m) with (IZR (2^k * (m/2^k) + m mod 2^k))%R by (f_equal; lia).
    rewrite plus_IZR, mult_IZR. field. lra. }
  rewrite Hfrac.
  assert (Hhalf_eq : (/ 2 = IZR half / IZR (2 ^ k))%R).
  { unfold half. assert (Hk2 : (2^k = 2 * 2^(k-1))%Z)
      by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
    rewrite Hk2, mult_IZR. field.
    apply not_0_IZR; lia. }
  rewrite Hhalf_eq.
  (* Now: Rcompare (IZR r / IZR(2^k)) (IZR half / IZR(2^k)) *)
  (* Since IZR(2^k) > 0, this equals comparing IZR r with IZR half *)
  destruct (Z.compare_spec r half) as [Heq|Hlt|Hgt].
  - (* r = half: tie *)
    assert (Hrc : Rcompare (IZR r / IZR (2^k)) (IZR half / IZR (2^k)) = Eq).
    { apply Rcompare_Eq. rewrite Heq. reflexivity. }
    rewrite Hrc.
    rewrite Zceil_floor_neq.
    + fold q. destruct (Z.even q) eqn:Eqe.
      * rewrite Htie_even by auto. reflexivity.
      * rewrite Zfloor_div by lia. fold q. rewrite Htie_odd by auto. reflexivity.
    + rewrite Zfloor_div by lia.
      apply Rlt_not_eq. unfold Rdiv.
      apply Rmult_lt_reg_r with (r := IZR (2^k)); [lra|].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
      rewrite <- mult_IZR; apply IZR_lt. pose proof (Z.div_mod m (2^k) ltac:(lia)). unfold r, half in *. lia.
  - (* r < half: round down *)
    assert (Hrc : Rcompare (IZR r / IZR (2^k)) (IZR half / IZR (2^k)) = Lt).
    { apply Rcompare_Lt. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; lra|].
      apply IZR_lt. lia. }
    rewrite Hrc. rewrite Hdown by (unfold r, half in *; lia). reflexivity.
  - (* r > half: round up *)
    assert (Hrc : Rcompare (IZR r / IZR (2^k)) (IZR half / IZR (2^k)) = Gt).
    { apply Rcompare_Gt. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; lra|].
      apply IZR_lt. lia. }
    rewrite Hrc.
    rewrite Zceil_floor_neq.
    + rewrite Zfloor_div by lia. fold q. rewrite Hup by (unfold r, half in *; lia). reflexivity.
    + rewrite Zfloor_div by lia.
      apply Rlt_not_eq. unfold Rdiv.
      apply Rmult_lt_reg_r with (r := IZR (2^k)); [lra|].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
      rewrite <- mult_IZR. apply IZR_lt.
      pose proof (Z.div_mod m (2^k) ltac:(lia)). unfold r in *. lia.
Qed.

(* ============================================================ *)
(* Summary                                                       *)
(* ============================================================ *)

(* FULLY PROVED (parametric, all format sizes):
   
   Guard/sticky classification:
   1. remainder_lt_half
   2. remainder_eq_half
   3. remainder_gt_half
   4. guard_sticky_false_iff_mod_zero
   
   All five rounding modes:
   5. bv_round_NE_correct (4 cases)
   6. bv_round_RTZ
   7. bv_round_RTP_pos
   8. bv_round_RTN_neg
   9. bv_round_RNA
   
   Bridge to Flocq:
   10. bv_round_eq_Znearest: bv_round(NE) = Flocq's Znearest
       This connects symfpu's bitvector rounding to Flocq's
       real-number rounding model.
   
   REMAINING:
   - Subnormal rounding (variable position)
   - Overflow/underflow detection
   - Compose with arithmetic core
*)
