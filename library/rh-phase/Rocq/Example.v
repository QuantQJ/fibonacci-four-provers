From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

(* A concrete exponential tail estimate. These elementary real inequalities
   do not establish the analytic hypotheses needed for a proof of full RH. *)
Theorem decay_after (A rate eta s : R)
    (hA : 0 <= A) (hr : 0 < rate) (he : 0 < eta)
    (hs : (A / eta) / rate <= s) :
    A * exp (-(rate * s)) < eta.
Proof.
  assert (hc1 : ((A / eta) / rate) * rate = A / eta).
  { field. lra. }
  assert (hc2 : (A / eta) * eta = A).
  { field. lra. }
  assert (hb1 : A / eta <= rate * s) by nra.
  assert (hb2 : A <= eta * (rate * s)) by nra.
  pose proof (exp_ineq1_le (rate * s)) as hx.
  pose proof (exp_pos (-(rate * s))) as hp.
  assert (hinv : exp (rate * s) * exp (-(rate * s)) = 1).
  { rewrite <- exp_plus. replace (rate * s + -(rate * s)) with 0 by ring.
    apply exp_0. }
  assert (hlarge : A < eta * exp (rate * s)) by nra.
  assert (hmul : A * exp (-(rate * s)) <
       (eta * exp (rate * s)) * exp (-(rate * s))).
  { apply Rmult_lt_compat_r; assumption. }
  rewrite Rmult_assoc, hinv, Rmult_1_r in hmul. exact hmul.
Qed.

Theorem two_term_decay (A C r d eta : R)
    (hA : 0 <= A) (hC : 0 <= C)
    (hr : 0 < r) (hd : 0 < d) (he : 0 < eta) :
    exists T, forall s, T <= s ->
      A * exp (-(r * s)) + C * exp (-(d * s)) < eta.
Proof.
  exists (Rmax ((A / (eta / 2)) / r) ((C / (eta / 2)) / d)).
  intros s hs.
  assert (he2 : 0 < eta / 2) by lra.
  assert (ha : (A / (eta / 2)) / r <= s).
  { eapply Rle_trans; [apply Rmax_l | exact hs]. }
  assert (hc : (C / (eta / 2)) / d <= s).
  { eapply Rle_trans; [apply Rmax_r | exact hs]. }
  pose proof (decay_after A r (eta / 2) s hA hr he2 ha).
  pose proof (decay_after C d (eta / 2) s hC hd he2 hc).
  lra.
Qed.

Theorem rh_normalized_small (A C M eps : R)
    (hA : 0 <= A) (hC : 0 <= C) (hM : 0 < M) (heps : 0 < eps) :
    exists T, forall s, T <= s ->
      A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s)) < 1.
Proof.
  apply two_term_decay; try assumption; lra.
Qed.

(* If a separate analytic argument bounds a positive dominant term by this
   tail, the eventually small tail contradicts that bound. *)
Theorem tail_contradiction (A C M eps : R)
    (hA : 0 <= A) (hC : 0 <= C) (hM : 0 < M) (heps : 0 < eps) :
    exists T, forall s m E, T <= s -> 1 <= m -> 0 < E ->
      m * E <=
        (A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s))) * E ->
      False.
Proof.
  destruct (rh_normalized_small A C M eps hA hC hM heps) as [T hT].
  exists T. intros s m E hs hm hE hb.
  specialize (hT s hs). nra.
Qed.

From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

(* Actual cosine periodicity and the Archimedean property provide arbitrarily
   late negative phases. No RH or Gaussian estimate is assumed here. *)
Theorem cosine_odd (k : nat) : cos ((2 * INR k + 1) * PI) = -1.
Proof.
  replace ((2 * INR k + 1) * PI) with (PI + 2 * INR k * PI) by ring.
  rewrite cos_period. apply cos_PI.
Qed.

Theorem phase_exists (omega S : R) (hw : 0 < omega) :
    exists s : R, S <= s /\ cos (omega * s) = -1.
Proof.
  pose proof PI_RGT_0 as hpi.
  destruct (INR_archimed (2 * PI) (omega * S)) as [k hk]; [lra |].
  exists (((2 * INR k + 1) * PI) / omega).
  assert (hc : omega * (((2 * INR k + 1) * PI) / omega) =
      (2 * INR k + 1) * PI).
  { field. lra. }
  split.
  - nra.
  - rewrite hc. apply cosine_odd.
Qed.

(* The eventual positive-scale and upper-bound estimates are explicit inputs.
   In an RH application, the full Gaussian bounds still need separate proofs. *)
Theorem phase_contradiction (omega S : R) (hw : 0 < omega)
    (q E : R -> R) (m : R) (hm : 1 <= m)
    (hE : forall s, S <= s -> 0 < E s)
    (hq : forall s, S <= s -> q s < 1)
    (hbound : forall s, S <= s ->
      (-m * cos (omega * s)) * E s <= q s * E s) : False.
Proof.
  destruct (phase_exists omega S hw) as [s [hs hcos]].
  specialize (hE s hs). specialize (hq s hs). specialize (hbound s hs).
  rewrite hcos in hbound. nra.
Qed.

(* This assembly proves impossibility of the displayed eventual exponential
   bound. Deriving that bound from Gaussian or zeta data remains separate. *)
Theorem normalized_oscillation_impossible (omega S m A C M eps : R)
    (hw : 0 < omega) (hm : 1 <= m)
    (hA : 0 <= A) (hC : 0 <= C) (hM : 0 < M) (heps : 0 < eps)
    (hbound : forall s, S <= s ->
      (-m * cos (omega * s)) * exp (M * s) <=
        A * exp ((M - eps) * s) + C * exp (-(3 / 4) * s)) : False.
Proof.
  destruct (rh_normalized_small A C M eps hA hC hM heps) as [T hT].
  apply (phase_contradiction omega (Rmax S T) hw
    (fun s => A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s)))
    (fun s => exp (M * s)) m hm).
  - intros s hs. apply exp_pos.
  - intros s hs. apply hT.
    eapply Rle_trans; [apply Rmax_r | exact hs].
  - intros s hs.
    assert (hS : S <= s).
    { eapply Rle_trans; [apply Rmax_l | exact hs]. }
    specialize (hbound s hS).
    assert (ha : exp (-(eps * s)) * exp (M * s) = exp ((M - eps) * s)).
    { rewrite <- exp_plus. f_equal. ring. }
    assert (hc : exp (-((M + 3 / 4) * s)) * exp (M * s) =
        exp (-(3 / 4) * s)).
    { rewrite <- exp_plus. f_equal. ring. }
    cbn. rewrite Rmult_plus_distr_r.
    rewrite !Rmult_assoc, ha, hc. nra.
Qed.
