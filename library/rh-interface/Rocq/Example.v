From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

(* These interfaces record conditional proof obligations.  No facts about
   zeta zeros, analytic continuation, or heat transforms are postulated. *)
Definition heat_positive (T : R -> R -> R) : Prop :=
  forall b, 0 < b -> b <= 1 -> forall a, 0 <= T b a.

Definition critical_line {Z : Type} (zero : Z -> Prop) (re : Z -> R) : Prop :=
  forall z, zero z -> re z = 1 / 2.

(* The coordinate equation and the real-ordinate property are explicit inputs. *)
Theorem ordinate_reduction
    (Z : Type) (zero : Z -> Prop) (re im : Z -> R)
    (hcoord : forall z, im z = 1 / 2 - re z)
    (hreal : forall z, zero z -> im z = 0) :
    critical_line zero re.
Proof.
  intros z hz. specialize (hcoord z). specialize (hreal z hz). lra.
Qed.

(* Enumeration, detection, and the forward analytic implication must be
   supplied by a separate development; this theorem only combines them. *)
Theorem heat_criterion
    (Z I : Type) (zero : Z -> Prop) (re im : Z -> R)
    (at_index : I -> Z) (T : R -> R -> R)
    (hcoord : forall z, im z = 1 / 2 - re z)
    (henum : forall z, zero z -> exists i, at_index i = z)
    (hdetect : heat_positive T -> forall i, im (at_index i) = 0)
    (hforward : critical_line zero re -> heat_positive T) :
    critical_line zero re <-> heat_positive T.
Proof.
  split; [exact hforward |].
  intros hp z hz.
  destruct (henum z hz) as [i hi].
  pose proof (hdetect hp i) as him.
  rewrite hi in him.
  specialize (hcoord z). lra.
Qed.

(* Equality is required only on the domain used by heat_positive. *)
Theorem arithmetic_transfer
    (RH : Prop) (T A : R -> R -> R)
    (heq : forall b, 0 < b -> b <= 1 -> forall a, T b a = A b a)
    (hcriterion : RH <-> heat_positive T) :
    RH <-> heat_positive A.
Proof.
  split.
  - intros hr b hb hb1 a.
    rewrite <- (heq b hb hb1 a).
    exact (proj1 hcriterion hr b hb hb1 a).
  - intros ha. apply (proj2 hcriterion).
    intros b hb hb1 a.
    rewrite (heq b hb hb1 a).
    exact (ha b hb hb1 a).
Qed.

Theorem dominant_contradiction (m E q : R)
    (hm : 1 <= m) (hE : 0 < E) (hq : q < 1)
    (hbound : m * E <= q * E) : False.
Proof. nra. Qed.

Theorem shifted_height (beta gamma alpha delta : R) :
    beta ^ 2 - (gamma - (alpha + delta)) ^ 2 =
    beta ^ 2 - (gamma - alpha) ^ 2 +
      2 * delta * (gamma - alpha) - delta ^ 2.
Proof. ring. Qed.
