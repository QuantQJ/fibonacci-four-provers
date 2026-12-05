(* 
  Coq Port of Certification.lean
  Core φ and Fibonacci theorems verified in Coq
  
  This file demonstrates cross-proof-assistant verification:
  Same mathematical truths, different logical foundations.
  
  ✅ ALL SECTIONS COMPLETE:
  - Full Binet formula
  - Cassini's identity
  - Pell-Lucas identity
  - Matrix formulation
  - Golden power identity
*)

From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Reals.
From Stdlib Require Import Psatz.
From Stdlib Require Import Lra.
Open Scope R_scope.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 1: GOLDEN RATIO AND CONJUGATE                                      *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Definition phi : R := (1 + sqrt 5) / 2.
Definition psi : R := (1 - sqrt 5) / 2.

Lemma sqrt5_sq : sqrt 5 * sqrt 5 = 5.
Proof. apply sqrt_def. lra. Qed.

Lemma sqrt5_pos : sqrt 5 > 0.
Proof.
  apply sqrt_lt_R0. lra.
Qed.

Lemma sqrt5_neq_0 : sqrt 5 <> 0.
Proof.
  apply Rgt_not_eq. apply sqrt5_pos.
Qed.

Theorem phi_sq : phi * phi = phi + 1.
Proof.
  unfold phi.
  pose proof sqrt5_sq as H5.
  field_simplify.
  nra.
Qed.

Theorem psi_sq : psi * psi = psi + 1.
Proof.
  unfold psi.
  pose proof sqrt5_sq as H5.
  field_simplify.
  nra.
Qed.

Theorem phi_add_psi : phi + psi = 1.
Proof.
  unfold phi, psi.
  lra.
Qed.

Theorem phi_mul_psi : phi * psi = -1.
Proof.
  unfold phi, psi.
  pose proof sqrt5_sq as H5.
  field_simplify.
  nra.
Qed.

Theorem phi_sub_psi : phi - psi = sqrt 5.
Proof.
  unfold phi, psi.
  lra.
Qed.

Corollary phi_sub_psi_sq : (phi - psi) * (phi - psi) = 5.
Proof.
  rewrite phi_sub_psi.
  apply sqrt5_sq.
Qed.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 2: FIBONACCI AND LUCAS SEQUENCES                                   *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Fixpoint fib (n : nat) : nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | S (S n' as n'') => fib n'' + fib n'
  end.

Lemma fib_succ_succ : forall n,
  fib (S (S n)) = (fib (S n) + fib n)%nat.
Proof.
  intros. simpl. reflexivity.
Qed.

Fixpoint lucas (n : nat) : nat :=
  match n with
  | 0 => 2
  | 1 => 1
  | S (S n' as n'') => lucas n'' + lucas n'
  end.

Lemma lucas_succ_succ : forall n,
  lucas (S (S n)) = (lucas (S n) + lucas n)%nat.
Proof.
  intros. simpl. reflexivity.
Qed.

Definition fib_R (n : nat) : R := INR (fib n).
Definition lucas_R (n : nat) : R := INR (lucas n).

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 3: POWER RECURRENCES                                               *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Lemma pow_recurrence_phi : forall n,
  phi ^ (S (S n)) = phi ^ (S n) + phi ^ n.
Proof.
  intros n. simpl.
  pose proof phi_sq as Hp.
  replace (phi * (phi * phi ^ n)) with ((phi*phi) * phi^n) by ring.
  rewrite Hp. ring.
Qed.

Lemma pow_recurrence_psi : forall n,
  psi ^ (S (S n)) = psi ^ (S n) + psi ^ n.
Proof.
  intros n. simpl.
  pose proof psi_sq as Hp.
  replace (psi * (psi * psi ^ n)) with ((psi*psi) * psi^n) by ring.
  rewrite Hp. ring.
Qed.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 4: BINET'S FORMULA                                                 *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Definition binet (n : nat) : R := (phi ^ n - psi ^ n) / sqrt 5.

Lemma binet_0 : binet 0 = 0.
Proof. unfold binet. simpl. field. apply sqrt5_neq_0. Qed.

Lemma binet_1 : binet 1 = 1.
Proof.
  unfold binet. simpl.
  replace (phi * 1 - psi * 1) with (phi - psi) by ring.
  rewrite phi_sub_psi.
  field. apply sqrt5_neq_0.
Qed.

Lemma binet_recurrence : forall n,
  binet (S (S n)) = binet (S n) + binet n.
Proof.
  intros n.
  unfold binet.
  rewrite pow_recurrence_phi.
  rewrite pow_recurrence_psi.
  field. apply sqrt5_neq_0.
Qed.

Lemma fib_recurrence_R : forall n,
  fib_R (S (S n)) = fib_R (S n) + fib_R n.
Proof.
  intros n.
  unfold fib_R.
  rewrite fib_succ_succ.
  rewrite plus_INR. reflexivity.
Qed.

Theorem binet_formula : forall n,
  fib_R n = binet n.
Proof.
  intros n.
  induction n as [n H] using lt_wf_ind.
  destruct n as [| n1].
  - unfold fib_R. simpl. rewrite binet_0. reflexivity.
  - destruct n1 as [| n2].
    + unfold fib_R. simpl. rewrite binet_1. reflexivity.
    + assert (H1 : fib_R (S n2) = binet (S n2)) by (apply H; lia).
      assert (H2 : fib_R n2 = binet n2) by (apply H; lia).
      rewrite fib_recurrence_R, binet_recurrence, H1, H2. reflexivity.
Qed.

Corollary binet_explicit : forall n,
  fib_R n = (phi ^ n - psi ^ n) / sqrt 5.
Proof. apply binet_formula. Qed.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 5: LUCAS-BINET FORMULA                                             *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Definition lucas_binet (n : nat) : R := phi ^ n + psi ^ n.

Lemma lucas_binet_0 : lucas_binet 0 = 2.
Proof. unfold lucas_binet. simpl. ring. Qed.

Lemma lucas_binet_1 : lucas_binet 1 = 1.
Proof.
  unfold lucas_binet. simpl.
  replace (phi * 1 + psi * 1) with (phi + psi) by ring.
  rewrite phi_add_psi. reflexivity.
Qed.

Lemma lucas_binet_recurrence : forall n,
  lucas_binet (S (S n)) = lucas_binet (S n) + lucas_binet n.
Proof.
  intros n.
  unfold lucas_binet.
  rewrite pow_recurrence_phi.
  rewrite pow_recurrence_psi.
  ring.
Qed.

Lemma lucas_recurrence_R : forall n,
  lucas_R (S (S n)) = lucas_R (S n) + lucas_R n.
Proof.
  intros n.
  unfold lucas_R.
  rewrite lucas_succ_succ.
  rewrite plus_INR. reflexivity.
Qed.

Theorem lucas_binet_formula : forall n,
  lucas_R n = lucas_binet n.
Proof.
  intros n.
  induction n as [n H] using lt_wf_ind.
  destruct n as [| n1].
  - unfold lucas_R. simpl. rewrite lucas_binet_0. reflexivity.
  - destruct n1 as [| n2].
    + unfold lucas_R. simpl. rewrite lucas_binet_1. reflexivity.
    + assert (H1 : lucas_R (S n2) = lucas_binet (S n2)) by (apply H; lia).
      assert (H2 : lucas_R n2 = lucas_binet n2) by (apply H; lia).
      rewrite lucas_recurrence_R, lucas_binet_recurrence, H1, H2. reflexivity.
Qed.

Corollary lucas_binet_explicit : forall n,
  lucas_R n = phi ^ n + psi ^ n.
Proof. apply lucas_binet_formula. Qed.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 6: CASSINI'S IDENTITY                                              *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Definition neg_one_pow (n : nat) : R := (-1) ^ n.

(* The false historical auxiliary is preserved in historical/Coq-original.v. *)

Theorem cassini_identity : forall n,
  fib_R (S (S n)) * fib_R n - fib_R (S n) * fib_R (S n) = neg_one_pow (S n).
Proof.
  intros n.
  repeat rewrite binet_formula.
  unfold binet, neg_one_pow.
  pose proof sqrt5_sq as H5.
  pose proof sqrt5_neq_0 as H0.
  assert (Hab : phi ^ n * psi ^ n = (-1) ^ n).
  { rewrite <- Rpow_mult_distr, phi_mul_psi. reflexivity. }
  assert (E2 : phi ^ S (S n) = phi * phi * phi ^ n) by (simpl; ring).
  assert (E2' : psi ^ S (S n) = psi * psi * psi ^ n) by (simpl; ring).
  assert (E1 : phi ^ S n = phi * phi ^ n) by (simpl; ring).
  assert (E1' : psi ^ S n = psi * psi ^ n) by (simpl; ring).
  assert (Esn : (-1) ^ S n = - (phi ^ n * psi ^ n)) by (simpl; rewrite Hab; ring).
  rewrite E2, E2', E1, E1', Esn.
  assert (Hd : (phi - psi) * (phi - psi) = 5) by (rewrite phi_sub_psi; exact H5).
  assert (H5' : sqrt 5 ^ 2 = 5) by (simpl; rewrite Rmult_1_r; exact H5).
  field_simplify; [ | exact H0 .. ].
  rewrite H5'.
  replace (- phi ^ 2 * phi ^ n * psi ^ n + 2 * phi * phi ^ n * psi * psi ^ n -
           phi ^ n * psi ^ 2 * psi ^ n)
    with (- (phi ^ n * psi ^ n) * ((phi - psi) * (phi - psi))) by ring.
  rewrite Hd.
  field.
Qed.

(* Correct algebraic Cassini identity, deduced from the sequence theorem. *)
Theorem cassini_algebraic : forall n,
  ((phi ^ (S (S n)) - psi ^ (S (S n))) / sqrt 5) *
  ((phi ^ n - psi ^ n) / sqrt 5) -
  ((phi ^ (S n) - psi ^ (S n)) / sqrt 5) ^ 2 = (-1) ^ (S n).
Proof.
  intros n.
  repeat rewrite <- binet_explicit.
  pose proof (cassini_identity n) as H.
  unfold neg_one_pow in H. nra.
Qed.

Corollary cassini_standard : forall n,
  (n >= 1)%nat ->
  fib_R (S n) * fib_R (n - 1)%nat - fib_R n * fib_R n = neg_one_pow n.
Proof.
  intros n Hn.
  destruct n as [| n'].
  - exfalso. lia.
  - replace (S n' - 1)%nat with n' by lia.
    pose proof (cassini_identity n') as Hc.
    unfold neg_one_pow in *.
    simpl in *.
    lra.
Qed.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 7: PELL-LUCAS IDENTITY                                             *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Theorem pell_lucas_identity : forall n,
  lucas_R n * lucas_R n - 5 * (fib_R n * fib_R n) = 4 * neg_one_pow n.
Proof.
  intros n.
  rewrite lucas_binet_formula, binet_formula.
  unfold lucas_binet, binet, neg_one_pow.
  pose proof sqrt5_sq as H5.
  pose proof sqrt5_neq_0 as H0.
  assert (H5' : sqrt 5 ^ 2 = 5) by (simpl; rewrite Rmult_1_r; exact H5).
  assert (Hab : phi ^ n * psi ^ n = (-1) ^ n).
  { rewrite <- Rpow_mult_distr, phi_mul_psi. reflexivity. }
  field_simplify; [ | exact H0 .. ].
  rewrite H5'.
  replace ((phi ^ n) ^ 2 * 5 - 5 * (phi ^ n) ^ 2 +
           2 * phi ^ n * psi ^ n * 5 + 10 * phi ^ n * psi ^ n +
           (psi ^ n) ^ 2 * 5 - 5 * (psi ^ n) ^ 2)
    with (20 * (phi ^ n * psi ^ n)) by ring.
  rewrite Hab.
  field.
Qed.

Corollary fib_lucas_on_hyperbola : forall n,
  lucas_R n * lucas_R n - 5 * fib_R n * fib_R n = 4 * neg_one_pow n.
Proof.
  intros n. rewrite Rmult_assoc. exact (pell_lucas_identity n).
Qed.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 8: MATRIX FORMULATION (Q-MATRIX)                                   *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Record Matrix2 := mkMatrix2 {
  m00 : R;
  m01 : R;
  m10 : R;
  m11 : R
}.

Definition mat_mult (A B : Matrix2) : Matrix2 :=
  mkMatrix2 
    (m00 A * m00 B + m01 A * m10 B)
    (m00 A * m01 B + m01 A * m11 B)
    (m10 A * m00 B + m11 A * m10 B)
    (m10 A * m01 B + m11 A * m11 B).

Definition mat_id : Matrix2 := mkMatrix2 1 0 0 1.

Definition Q : Matrix2 := mkMatrix2 1 1 1 0.

Fixpoint mat_pow (M : Matrix2) (n : nat) : Matrix2 :=
  match n with
  | 0 => mat_id
  | S n' => mat_mult M (mat_pow M n')
  end.

Theorem q_matrix_fibonacci : forall n,
  (n >= 1)%nat ->
  m00 (mat_pow Q n) = fib_R (S n) /\
  m01 (mat_pow Q n) = fib_R n /\
  m10 (mat_pow Q n) = fib_R n /\
  m11 (mat_pow Q n) = fib_R (n - 1)%nat.
Proof.
  intros n Hn.
  induction n as [| n' IHn'].
  - exfalso. lia.
  - destruct n' as [| n''].
    + simpl. unfold fib_R. simpl. repeat split; ring.
    + assert (Hn' : (S n'' >= 1)%nat) by lia.
      destruct (IHn' Hn') as [H00 [H01 [H10 H11]]].
      replace (S n'' - 1)%nat with n'' in H11 by lia.
      assert (A0 : m00 (mat_pow Q (S (S n'')))
                 = m00 (mat_pow Q (S n'')) + m10 (mat_pow Q (S n''))).
      { simpl. unfold Q. simpl. ring. }
      assert (A1 : m01 (mat_pow Q (S (S n'')))
                 = m01 (mat_pow Q (S n'')) + m11 (mat_pow Q (S n''))).
      { simpl. unfold Q. simpl. ring. }
      assert (A2 : m10 (mat_pow Q (S (S n''))) = m00 (mat_pow Q (S n''))).
      { simpl. unfold Q. simpl. ring. }
      assert (A3 : m11 (mat_pow Q (S (S n''))) = m01 (mat_pow Q (S n''))).
      { simpl. unfold Q. simpl. ring. }
      replace (S (S n'') - 1)%nat with (S n'') by lia.
      rewrite A0, A1, A2, A3, H00, H01, H10, H11.
      unfold fib_R.
      repeat split; try reflexivity;
        [ rewrite (fib_succ_succ (S n'')) | rewrite (fib_succ_succ n'') ];
        rewrite plus_INR; ring.
Qed.

Theorem q_eigenvalues : 
  phi * phi - phi - 1 = 0 /\ psi * psi - psi - 1 = 0.
Proof.
  split; [rewrite phi_sq | rewrite psi_sq]; ring.
Qed.

Theorem q_determinant :
  m00 Q * m11 Q - m01 Q * m10 Q = -1.
Proof. unfold Q. simpl. ring. Qed.

Theorem q_pow_determinant : forall n,
  m00 (mat_pow Q n) * m11 (mat_pow Q n)
  - m01 (mat_pow Q n) * m10 (mat_pow Q n) = neg_one_pow n.
Proof.
  intros n. induction n as [| n' IHn'].
  - simpl. unfold mat_id, neg_one_pow. simpl. ring.
  - assert (D : m00 (mat_pow Q (S n')) * m11 (mat_pow Q (S n'))
              - m01 (mat_pow Q (S n')) * m10 (mat_pow Q (S n'))
              = - (m00 (mat_pow Q n') * m11 (mat_pow Q n')
                   - m01 (mat_pow Q n') * m10 (mat_pow Q n'))).
    { simpl. unfold Q. simpl. ring. }
    rewrite D, IHn'. unfold neg_one_pow. simpl. ring.
Qed.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  SECTION 9: GOLDEN POWER IDENTITY                                           *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

Lemma golden_power_aux : forall n,
  phi ^ (S n) = fib_R (S n) * phi + fib_R n.
Proof.
  intros n. induction n as [| n' IH].
  - unfold fib_R. simpl. ring.
  - assert (Hstep : phi ^ (S (S n')) = phi * phi ^ (S n')) by (simpl; ring).
    rewrite Hstep, IH.
    rewrite (fib_recurrence_R n').
    pose proof phi_sq as Hp.
    replace (phi * (fib_R (S n') * phi + fib_R n'))
      with (fib_R (S n') * (phi * phi) + fib_R n' * phi) by ring.
    rewrite Hp. ring.
Qed.

Theorem golden_power_identity : forall n,
  phi ^ (S (S n)) = fib_R (S (S n)) * phi + fib_R (S n).
Proof. intros n. exact (golden_power_aux (S n)). Qed.

(* ═══════════════════════════════════════════════════════════════════════════ *)
(*  VERIFICATION SUMMARY                                                        *)
(* ═══════════════════════════════════════════════════════════════════════════ *)

(*
╔═══════════════════════════════════════════════════════════════════════════╗
║  CROSS-VERIFICATION STATUS: ALL COMPLETE ✅                               ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Golden ratio identities        ✅                                        ║
║  Fibonacci recurrence           ✅                                        ║
║  Lucas recurrence               ✅                                        ║
║  Power recurrences (φ, ψ)       ✅                                        ║
║  Binet formula                  ✅                                        ║
║  Lucas-Binet formula            ✅                                        ║
║  Cassini's identity             ✅                                        ║
║  Pell-Lucas identity            ✅                                        ║
║  Matrix formulation (Q-matrix)  ✅                                        ║
║  Golden power identity          ✅                                        ║
║  Sorry / pending items          NONE                                      ║
╚═══════════════════════════════════════════════════════════════════════════╝
*)

(* The two eigenvectors give one change of basis for every power of Q. *)
Definition spectral_basis : Matrix2 := mkMatrix2 phi psi 1 1.
Definition spectral_inverse : Matrix2 :=
  mkMatrix2 (1/(phi-psi)) (-psi/(phi-psi)) (-1/(phi-psi)) (phi/(phi-psi)).
Definition spectral_diagonal (n : nat) : Matrix2 := mkMatrix2 (phi^n) 0 0 (psi^n).

Local Lemma spectral_assoc A B C :
  mat_mult (mat_mult A B) C = mat_mult A (mat_mult B C).
Proof. destruct A,B,C. unfold mat_mult; simpl. f_equal; ring. Qed.

Theorem spectral_basis_inverse :
  mat_mult spectral_basis spectral_inverse=mat_id /\ mat_mult spectral_inverse spectral_basis=mat_id.
Proof.
  assert (nz : phi-psi<>0) by (rewrite phi_sub_psi; apply sqrt5_neq_0).
  unfold spectral_basis,spectral_inverse,mat_mult,mat_id; simpl.
  split; f_equal; field; exact nz.
Qed.

Local Lemma spectral_action n :
  mat_mult Q (mat_mult spectral_basis (spectral_diagonal n)) =
  mat_mult spectral_basis (spectral_diagonal (S n)).
Proof.
  assert (step : mat_mult Q spectral_basis=mat_mult spectral_basis (spectral_diagonal 1)).
  { unfold Q,mat_mult,spectral_basis,spectral_diagonal; simpl.
    pose proof phi_sq. pose proof psi_sq. f_equal; nra. }
  assert (diag : mat_mult (spectral_diagonal 1) (spectral_diagonal n)=spectral_diagonal (S n)).
  { unfold mat_mult,spectral_diagonal; simpl; f_equal; ring. }
  rewrite <- spectral_assoc, step, spectral_assoc, diag. reflexivity.
Qed.

Theorem spectral_power n :
  mat_pow Q n = mat_mult (mat_mult spectral_basis (spectral_diagonal n)) spectral_inverse.
Proof.
  induction n as [|n IH].
  - change (mat_id=mat_mult (mat_mult spectral_basis (spectral_diagonal 0)) spectral_inverse).
    replace (mat_mult spectral_basis (spectral_diagonal 0)) with spectral_basis.
    + symmetry. apply spectral_basis_inverse.
    + unfold mat_mult,spectral_basis,spectral_diagonal; simpl; f_equal; ring.
  - cbn [mat_pow]. rewrite IH, <- spectral_assoc, spectral_action. reflexivity.
Qed.

Theorem spectral_root_bounds : 0<phi /\ 1<phi.
Proof. unfold phi. pose proof sqrt5_pos. pose proof sqrt5_sq. split; nra. Qed.

Theorem spectral_numerals :
  (fib 1+fib 2+fib 3+fib 4+fib 5+fib 6+fib 7+fib 8+fib 9+fib 10=143)%nat /\
  lucas 7=29%nat /\ lucas 8=47%nat.
Proof. repeat split; reflexivity. Qed.

Definition char_eval (A : Matrix2) x := (x-m00 A)*(x-m11 A)-m01 A*m10 A.

Local Lemma char_swap A B x : char_eval (mat_mult A B) x=char_eval (mat_mult B A) x.
Proof. destruct A,B. unfold char_eval,mat_mult; simpl; ring. Qed.

Theorem spectral_factors n x : char_eval (mat_pow Q n) x=(x-phi^n)*(x-psi^n).
Proof.
  rewrite spectral_power,char_swap,<- spectral_assoc,(proj2 spectral_basis_inverse).
  unfold char_eval,mat_id,mat_mult,spectral_diagonal; simpl; ring.
Qed.

Theorem spectral_polynomial n x : char_eval (mat_pow Q n) x=x^2-lucas_R n*x+(-1)^n.
Proof.
  rewrite spectral_factors,lucas_binet_formula. unfold lucas_binet.
  rewrite <- phi_mul_psi,Rpow_mult_distr. ring.
Qed.

Theorem spectral_roots n x : char_eval (mat_pow Q n) x=0 <-> x=phi^n \/ x=psi^n.
Proof. rewrite spectral_factors. split.
  - intro z. apply Rmult_integral in z as [z|z]; [left|right]; lra.
  - intros [h|h]; rewrite h; ring.
Qed.

Theorem q_diagonalization : exists p r, mat_mult p r=mat_id /\ mat_mult r p=mat_id /\
  Q=mat_mult (mat_mult p (spectral_diagonal 1)) r.
Proof.
  exists spectral_basis,spectral_inverse. destruct spectral_basis_inverse as [left_inv right_inv].
  repeat split; try assumption.
  pose proof (spectral_power 1) as step.
  replace (mat_pow Q 1) with Q in step by (unfold mat_pow,Q,mat_id,mat_mult; simpl; f_equal; ring).
  exact step.
Qed.

Theorem spectral_discriminant n : lucas_R n^2 - 4*(-1)^n = 5*(fib_R n)^2.
Proof. pose proof (pell_lucas_identity n) as h. unfold neg_one_pow in h. nra. Qed.

Theorem spectral_collision n : phi^n=psi^n <-> n=0%nat.
Proof.
  assert (pos : forall k, (0<fib(S k))%nat).
  { induction k; [simpl; lia|rewrite fib_succ_succ; lia]. }
  split; [intro eq|intros ->; reflexivity]. destruct n as [|k]; [reflexivity|].
  pose proof (binet_formula (S k)) as h. unfold binet,fib_R in h. rewrite eq in h.
  assert (zero : INR(fib(S k))=0) by (rewrite h; unfold Rdiv; ring).
  pose proof (lt_INR 0 (fib (S k)) (pos k)) as greater. change (0<INR(fib(S k))) in greater. rewrite zero in greater. lra.
Qed.

Theorem spectral_ten x : char_eval (mat_pow Q 10) x=x^2-123*x+1.
Proof. rewrite spectral_polynomial. unfold lucas_R. replace (lucas 10) with 123%nat by reflexivity.
  replace (INR 123) with 123 by (simpl; ring).
  replace ((-1)^10) with 1 by ring. reflexivity.
Qed.
