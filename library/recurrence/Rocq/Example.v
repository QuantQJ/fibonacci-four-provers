From Stdlib Require Import Reals Psatz.
Open Scope R_scope.
Theorem recurrence_unique (u v : nat -> R) (P Q : R)
 (h0 : u 0%nat = v 0%nat) (h1 : u 1%nat = v 1%nat)
 (hu : forall n, u (S (S n)) = P*u (S n)+Q*u n)
 (hv : forall n, v (S (S n)) = P*v (S n)+Q*v n) : forall n, u n = v n.
Proof.
 assert (pair : forall n, u n = v n /\ u (S n) = v (S n)).
 { intro n; induction n as [|n [ih0 ih1]].
   - split; assumption.
   - split; [exact ih1|]. rewrite hu, hv, ih0, ih1. reflexivity. }
 intro n; exact (proj1 (pair n)).
Qed.
Theorem zero_initial (u : nat -> R) (P Q : R)
 (h0 : u 0%nat = 0) (h1 : u 1%nat = 0)
 (hu : forall n, u (S (S n)) = P*u (S n)+Q*u n) : forall n, u n = 0.
Proof.
 apply (recurrence_unique u (fun _ => 0) P Q h0 h1 hu).
 intro n; ring.
Qed.
Theorem scaled_solution (u : nat -> R) (P Q c : R)
 (hu : forall n, u (S (S n)) = P*u (S n)+Q*u n) :
 forall n, c*u (S (S n)) = P*(c*u (S n))+Q*(c*u n).
Proof. intro n; rewrite hu; ring. Qed.
