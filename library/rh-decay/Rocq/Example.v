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
