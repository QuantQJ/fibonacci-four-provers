From Stdlib Require Import Reals Psatz.
Open Scope R_scope.
Theorem reflected_strip (Z : R -> Prop) (b : R)
 (symm : forall x, Z x -> Z (1-x))
 (upper : forall x, Z x -> x <= b) (x : R) (hx : Z x) :
 1-b <= x /\ x <= b.
Proof. pose proof (upper (1-x) (symm x hx)); pose proof (upper x hx); split; lra. Qed.
Theorem quasi_strip (Z : R -> Prop)
 (symm : forall x, Z x -> Z (1-x))
 (upper : forall x, Z x -> x <= 7/8) (x : R) (hx : Z x) :
 1/8 <= x /\ x <= 7/8 /\ Rabs (1/2-x) <= 3/8 /\ Rabs (1/2-x) < 2/5.
Proof.
 destruct (reflected_strip Z (7/8) symm upper x hx) as [hl hu].
 assert (ha : Rabs (1/2-x) <= 3/8).
 { apply Rabs_le; split; lra. }
 repeat split; lra.
Qed.
Theorem decay_improvement :
 1-(1/2)^2 = 3/4 /\ 1-(2/5)^2 = 21/25 /\ 1-(1/2)^2 < 1-(2/5)^2.
Proof. repeat split; simpl; lra. Qed.
Theorem off_line_example :
 (forall x : R, x=1/8 \/ x=7/8 -> 1-x=1/8 \/ 1-x=7/8) /\
 (forall x : R, x=1/8 \/ x=7/8 -> x<=7/8) /\ (7/8 <> 1/2).
Proof.
 split.
 - intros x [h|h]; [right|left]; lra.
 - split; [intros x [h|h]|]; lra.
Qed.
Theorem centered_strip (Z : R -> Prop) (b : R)
 (symm : forall x, Z x -> Z (1-x)) (upper : forall x, Z x -> x <= b)
 (x : R) (hx : Z x) : Rabs (1/2-x) <= b-1/2.
Proof.
 destruct (reflected_strip Z b symm upper x hx) as [hl hu].
 apply Rabs_le; split; lra.
Qed.
Theorem three_quarters_strip (Z : R -> Prop)
 (symm : forall x, Z x -> Z (1-x)) (upper : forall x, Z x -> x <= 3/4)
 (x : R) (hx : Z x) : Rabs (1/2-x) <= 1/4.
Proof. pose proof (centered_strip Z (3/4) symm upper x hx); lra. Qed.
