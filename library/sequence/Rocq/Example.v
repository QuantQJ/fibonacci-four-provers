From Stdlib Require Import Arith Lia Ring List.

Definition follows (u : nat -> nat) := forall n, u (S (S n)) = u n + u (S n).
Fixpoint seq (a b n : nat) : nat :=
  match n with 0 => a | S j => match j with
    | 0 => b | S i => seq a b i + seq a b j end end.
Definition fib := seq 0 1.
Definition lucas := seq 2 1.
Fixpoint total (f : nat -> nat) (k : nat) :=
  match k with 0 => 0 | S j => total f j + f j end.

Section Windows.
Variable u : nat -> nat.
Hypothesis step : follows u.

Theorem window_sum n k :
  total (fun i => u (n+i)) k + u (S n) = u (S (n+k)).
Proof.
  induction k as [|k ih]; [now rewrite Nat.add_0_r|].
  cbn [total]. rewrite Nat.add_succ_r, step. lia.
Qed.

Theorem stride_sum n k :
  total (fun i => u (S (n+2*i))) k + u n = u (n+2*k).
Proof.
  induction k as [|k ih].
  - now rewrite Nat.mul_0_r, Nat.add_0_r.
  - cbn [total]. replace (n+2*S k) with (S (S (n+2*k))) by lia.
    rewrite step. lia.
Qed.

Theorem square_sum n k :
  total (fun i => u (S (n+i))^2) k + u n*u (S n) = u (n+k)*u (S (n+k)).
Proof.
  induction k as [|k ih]; [now rewrite Nat.add_0_r|].
  cbn [total]. rewrite Nat.add_succ_r, (step (n+k)).
  rewrite Nat.mul_add_distr_l, (Nat.mul_comm (u (S (n+k))) (u (n+k))), <- ih.
  rewrite Nat.pow_2_r. lia.
Qed.

Theorem ten_terms n : total (fun i => u (n+i)) 10 = 11*u (n+6).
Proof.
  pose proof (window_sum n 10) as endpoint.
  rewrite (Nat.add_comm n 10) in endpoint. rewrite (Nat.add_comm n 6).
  cbn [Nat.add] in endpoint |- *. repeat rewrite step in endpoint. repeat rewrite step. lia.
Qed.

Local Lemma show_step j : fib (S (S j)) = fib j + fib (S j).
Proof. reflexivity. Qed.

Theorem addition n k : u (S (n+k)) = fib k*u n + fib (S k)*u (S n).
Proof.
  assert (pair : forall j,
    u (S (n+j)) = fib j*u n + fib (S j)*u (S n) /\
    u (S (S (n+j))) = fib (S j)*u n + fib (S (S j))*u (S n)).
  { intro j; induction j as [|j [first second]].
    - rewrite Nat.add_0_r, step. cbn [fib seq]. lia.
    - rewrite Nat.add_succ_r. split; [exact second|].
      rewrite (step (S (n+j))), first, second.
      rewrite (show_step (S j)), (show_step j).
      ring. }
  exact (proj1 (pair k)).
Qed.
End Windows.

Theorem fib_ten n : total (fun i => fib (n+i)) 10 = 11*fib (n+6).
Proof. apply ten_terms. intros i; reflexivity. Qed.
Theorem lucas_ten n : total (fun i => lucas (n+i)) 10 = 11*lucas (n+6).
Proof. apply ten_terms. intros i; reflexivity. Qed.

Lemma fib_step : follows fib. Proof. intros n; reflexivity. Qed.
Theorem odd_double n : fib (S (n+n)) = fib n^2 + fib (S n)^2.
Proof. rewrite (addition fib fib_step n n), !Nat.pow_2_r. reflexivity. Qed.
Theorem even_double n : fib (S (S (n+n))) = fib (S n)*(fib n + fib (S (S n))).
Proof. pose proof (addition fib fib_step (S n) n) as h. cbn [Nat.add] in h. rewrite h. ring. Qed.
Theorem lucas_from_fib n : lucas (S n) = 2*fib n + fib (S n).
Proof. pose proof (addition lucas (fun _ => eq_refl) 0 n) as h.
  cbn [Nat.add] in h. rewrite h.
  cbn [lucas seq]. ring.
Qed.

Theorem gcd_shift u (h : follows u) n k :
  Nat.gcd (u (n+k)) (u (S (n+k))) = Nat.gcd (u n) (u (S n)).
Proof.
  induction k as [|k ih]; [now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r, (h (n+k)), Nat.gcd_add_diag_r, Nat.gcd_comm.
  exact ih.
Qed.
Theorem common_divisor u (h : follows u) n k d :
  (Nat.divide d (u (n+k)) /\ Nat.divide d (u (S (n+k)))) <->
  (Nat.divide d (u n) /\ Nat.divide d (u (S n))).
Proof.
  assert (both : forall a b, (Nat.divide d a /\ Nat.divide d b) <-> Nat.divide d (Nat.gcd a b)).
  { intros a b. split.
    - intros [ha hb]; now apply Nat.gcd_greatest.
    - intro hd; split; eapply Nat.divide_trans; [exact hd | apply Nat.gcd_divide_l |
        exact hd | apply Nat.gcd_divide_r]. }
  rewrite !both, (gcd_shift u h n k). reflexivity.
Qed.
Theorem fib_coprime n : Nat.gcd (fib n) (fib (S n)) = 1.
Proof. exact (gcd_shift fib fib_step 0 n). Qed.
Theorem lucas_coprime n : Nat.gcd (lucas n) (lucas (S n)) = 1.
Proof. exact (gcd_shift lucas (fun _ => eq_refl) 0 n). Qed.

(* Euclidean descent on Fibonacci indices. *)
Local Lemma gcd_cancel_factor a b c (cop : Nat.gcd a b = 1) :
  Nat.gcd a (b*c) = Nat.gcd a c.
Proof.
  apply Nat.gcd_unique.
  - apply Nat.gcd_divide_l.
  - apply Nat.divide_mul_r, Nat.gcd_divide_r.
  - intros d da dbc. apply Nat.gcd_greatest; [exact da|].
    apply (Nat.gauss d b c dbc), Nat.divide_1_r. rewrite <- cop.
    apply Nat.gcd_greatest; [eapply Nat.divide_trans; [apply Nat.gcd_divide_l|exact da] |
      apply Nat.gcd_divide_r].
Qed.

Theorem fib_gcd_add m n : Nat.gcd (fib m) (fib (n+m)) = Nat.gcd (fib m) (fib n).
Proof.
  destruct n as [|n].
  - rewrite Nat.add_0_l, Nat.gcd_diag. change (fib m = Nat.gcd (fib m) 0).
    now rewrite Nat.gcd_0_r.
  - replace (S n+m) with (S (m+n)) by lia.
    rewrite (addition fib fib_step m n).
    rewrite (Nat.add_comm (fib n*fib m)), Nat.gcd_add_mult_diag_r, Nat.mul_comm.
    apply gcd_cancel_factor, fib_coprime.
Qed.

Theorem fib_gcd_remainder m n :
  Nat.gcd (fib m) (fib (n mod m)) = Nat.gcd (fib m) (fib n).
Proof.
  assert (shift : forall k r, Nat.gcd (fib m) (fib (r+k*m)) = Nat.gcd (fib m) (fib r)).
  { induction k as [|k ih]; intro r.
    - cbn [Nat.mul]. now rewrite Nat.add_0_r.
    - replace (r+S k*m) with ((r+k*m)+m) by lia. rewrite fib_gcd_add. apply ih. }
  destruct m as [|m]; [now rewrite Nat.mod_0_r|].
  pose proof (Nat.div_mod n (S m) ltac:(lia)) as split.
  transitivity (Nat.gcd (fib (S m)) (fib (n mod S m+(n/S m)*S m))).
  - symmetry. apply shift.
  - f_equal. f_equal. lia.
Qed.

Theorem fib_gcd m n : Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n).
Proof.
  revert n. induction m as [m ih] using lt_wf_ind. intro n. destruct m as [|m].
  - change (Nat.gcd 0 (fib n) = fib (Nat.gcd 0 n)). now rewrite !Nat.gcd_0_l.
  - rewrite <- (fib_gcd_remainder (S m) n), Nat.gcd_comm,
      (ih (n mod S m) (Nat.mod_upper_bound n (S m) ltac:(lia)) (S m)),
      Nat.Lcm0.gcd_mod. reflexivity.
Qed.

Theorem fib_dvd_of_index m n (h : Nat.divide m n) : Nat.divide (fib m) (fib n).
Proof. apply Nat.divide_gcd_iff. rewrite fib_gcd. now rewrite (proj1 (Nat.divide_gcd_iff _ _) h). Qed.

Theorem fib_shared_divisor m n d :
  Nat.divide d (fib (Nat.gcd m n)) <-> Nat.divide d (fib m) /\ Nat.divide d (fib n).
Proof.
  rewrite <- fib_gcd. split.
  - intro h; split; eapply Nat.divide_trans; [exact h|apply Nat.gcd_divide_l|
      exact h|apply Nat.gcd_divide_r].
  - intros [hm hn]. now apply Nat.gcd_greatest.
Qed.

Definition first_zero_index d r :=
  0 < r /\ Nat.divide d (fib r) /\ forall k, 0 < k -> Nat.divide d (fib k) -> r <= k.

Theorem fib_rank_test d r (first : first_zero_index d r) n :
  Nat.divide d (fib n) <-> Nat.divide r n.
Proof.
  destruct first as [pos [hit least]]. split.
  - intro hn. apply Nat.divide_gcd_iff, Nat.le_antisymm.
    + apply Nat.divide_pos_le; [exact pos|apply Nat.gcd_divide_l].
    + apply least.
      * destruct (Nat.gcd r n) eqn:g; [apply Nat.gcd_eq_0 in g; lia|lia].
      * apply fib_shared_divisor. auto.
  - intro hn. eapply Nat.divide_trans; [exact hit|now apply fib_dvd_of_index].
Qed.

Theorem simultaneous_ranks a b r s (ra : first_zero_index a r) (rb : first_zero_index b s) n :
  (Nat.divide a (fib n) /\ Nat.divide b (fib n)) <-> Nat.divide (Nat.lcm r s) n.
Proof.
  rewrite (fib_rank_test _ _ ra), (fib_rank_test _ _ rb). split.
  - intros [hr hs]. now apply Nat.lcm_least.
  - intro h; split; eapply Nat.divide_trans; [apply Nat.divide_lcm_l|exact h|
      apply Nat.divide_lcm_r|exact h].
Qed.

Local Lemma fib_succ_pos k : 0 < fib (S k).
Proof.
  induction k as [|k ih]; [exact Nat.lt_0_1|].
  rewrite fib_step. lia.
Qed.

Local Lemma fib_monotone m n : m <= n -> fib m <= fib n.
Proof.
  intro h; induction h as [|n le ih]; [lia|].
  destruct n as [|n]; [change (fib m <= 1); change (fib m <= 0) in ih; lia|].
  rewrite fib_step. lia.
Qed.

Theorem fib_index_rank m (hm : 3 <= m) : first_zero_index (fib m) m.
Proof.
  split; [lia|]. split; [apply Nat.divide_refl|]. intros k pos hit.
  destruct (le_dec m k) as [done|early]; [exact done|].
  destruct m as [|[|[|j]]]; try lia.
  assert (small : fib k <= fib (S (S j))) by (apply fib_monotone; lia).
  assert (increase : fib (S (S j)) < fib (S (S (S j)))).
  { rewrite (fib_step (S j)). pose proof (fib_succ_pos j). lia. }
  destruct k; [lia|]. pose proof (Nat.divide_pos_le _ _ (fib_succ_pos k) hit). lia.
Qed.

Theorem fib_dvd_iff_index m n (hm : 3 <= m) :
  Nat.divide (fib m) (fib n) <-> Nat.divide m n.
Proof. exact (fib_rank_test _ _ (fib_index_rank m hm) n). Qed.

Theorem rank_certificate d r :
  first_zero_index d r <->
  0 < r /\ Nat.divide d (fib r) /\ forall k, 0 < k < r -> ~Nat.divide d (fib k).
Proof.
  unfold first_zero_index. split; intros [hr [hit minimal]]; repeat split; try assumption.
  - intros k [pos bound] hk. specialize (minimal k pos hk). lia.
  - intros k pos hk. destruct (le_dec r k); [assumption|].
    exfalso. apply (minimal k ltac:(lia) hk).
Qed.

Theorem rank_twelve : first_zero_index 12 12.
Proof.
  apply rank_certificate. split; [lia|]. split.
  - exists 12. reflexivity.
  - intros k bound. rewrite <- Nat.Lcm0.mod_divide.
    do 12 (destruct k as [|k]; [try lia; vm_compute; discriminate|]). lia.
Qed.
Theorem rank_seven : first_zero_index 7 8.
Proof.
  apply rank_certificate. split; [lia|]. split.
  - exists 3. reflexivity.
  - intros k bound. rewrite <- Nat.Lcm0.mod_divide.
    do 8 (destruct k as [|k]; [try lia; vm_compute; discriminate|]). lia.
Qed.
Theorem seven_and_twelve n :
  (Nat.divide 7 (fib n) /\ Nat.divide 12 (fib n)) <-> Nat.divide 24 n.
Proof. exact (simultaneous_ranks _ _ _ _ rank_seven rank_twelve n). Qed.

Theorem mixed_window_sum u v (hu : follows u) (hv : follows v) a b k :
  2*total (fun i => u (S (a+i))*v (S (b+i))) k + u a*v (S b)+u (S a)*v b =
  u (a+k)*v (S (b+k))+u (S (a+k))*v (b+k).
Proof.
  induction k as [|k ih]; [now rewrite !Nat.add_0_r|].
  cbn [total]. rewrite !Nat.add_succ_r, (hu (a+k)), (hv (b+k)). nia.
Qed.

Definition response (f : nat -> nat) n := total (fun i => f i * fib (n-i)) n.

Theorem response_step f n : response f (S (S n))=response f n+response f (S n)+f (S n).
Proof.
  assert (split_sum : forall k, k<=S n ->
    total (fun i => f i*fib (S (S n)-i)) k =
    total (fun i => f i*fib (n-i)) k + total (fun i => f i*fib (S n-i)) k).
  { induction k as [|k ih]; intros bound; [reflexivity|].
    cbn [total]. rewrite ih by lia.
    replace (S (S n)-k) with (S (S (n-k))) by lia.
    replace (S n-k) with (S (n-k)) by lia.
    rewrite (fib_step (n-k)). ring. }
  unfold response. change (total (fun i => f i*fib (S(S n)-i)) (S n) + f (S n)*fib (S (S n)-S n) = total (fun i => f i*fib (n-i)) n + total (fun i => f i*fib (S n-i)) (S n) + f (S n)).
  rewrite split_sum by lia. cbn [total]. rewrite Nat.sub_diag.
  replace (S (S n)-S n) with 1 by lia.
  change (fib 0) with 0. change (fib 1) with 1. lia.
Qed.

Theorem forced_solution z f (step : forall n, z (S(S n))=z n+z (S n)+f n) n :
  z (S n)=fib n*z 0+fib (S n)*z 1+response f n.
Proof.
  set (P := fun n => z (S n)=fib n*z 0+fib (S n)*z 1+response f n).
  assert (pair : forall k, P k /\ P (S k)).
  { intro k. induction k as [|k [a b]].
    - unfold P. cbn [response total fib seq]. pose proof (step 0). cbn in *. lia.
    - split; [exact b|]. unfold P in *. rewrite (step (S k)),a,b,response_step.
      rewrite (fib_step (S k)),(fib_step k). ring. }
  exact (proj1 (pair n)).
Qed.

Theorem forced_unique z w f
  (hs : forall n, z (S(S n))=z n+z (S n)+f n)
  (hw : forall n, w (S(S n))=w n+w (S n)+f n)
  (h0 : z 0=w 0) (h1 : z 1=w 1) n : z n=w n.
Proof. destruct n as [|n]; [exact h0|].
  rewrite (forced_solution z f hs),(forced_solution w f hw),h0,h1. reflexivity. Qed.

Theorem lucas_convolution n : response lucas n=S n*fib n.
Proof.
  assert (pair : forall k, response lucas k=S k*fib k /\ response lucas (S k)=S(S k)*fib (S k)).
  { intro k. induction k as [|k [a b]]; [split; reflexivity|].
    split; [exact b|]. rewrite response_step,a,b,lucas_from_fib,(fib_step k). nia. }
  exact (proj1 (pair n)).
Qed.

Local Lemma lucas_trace n : lucas n+fib n=2*fib (S n).
Proof. destruct n as [|n]; [reflexivity|]. rewrite lucas_from_fib,(fib_step n). ring. Qed.

Theorem fib_convolution n : 5*response fib n+fib n=n*lucas n.
Proof.
  set (P := fun k => 5*response fib k+fib k=k*lucas k).
  assert (pair : forall k, P k /\ P (S k)).
  { intro k. induction k as [|k [a b]]; [split; reflexivity|].
    split; [exact b|]. unfold P in *.
    assert (balance : 2*lucas k+lucas (S k)=5*fib (S k))
      by (pose proof (lucas_trace k); pose proof (lucas_from_fib k); lia).
    rewrite response_step,(fib_step k).
    change (lucas (S(S k))) with (lucas k+lucas (S k)). nia. }
  exact (proj1 (pair n)).
Qed.

Theorem response_superposition f g a b n :
  response (fun i => a*f i+b*g i) n=a*response f n+b*response g n.
Proof. unfold response. generalize n at 1 3 5. intro t.
  induction n as [|k ih]; [cbn [total]; ring|]. cbn [total]. rewrite ih. ring. Qed.

Theorem impulse_response m a n :
  response (fun i => if Nat.eq_dec i m then a else 0) n=a*fib (n-m).
Proof.
  assert (part : forall k, total (fun i => (if Nat.eq_dec i m then a else 0)*fib (n-i)) k =
    if Nat.ltb m k then a*fib (n-m) else 0).
  { induction k as [|k ih]; [reflexivity|]. cbn [total]. rewrite ih.
    destruct (Nat.eq_dec k m) as [->|ne].
    - rewrite Nat.ltb_irrefl. rewrite (proj2 (Nat.ltb_lt m (S m))) by lia. lia.
    - destruct (m <? k) eqn:h.
      + apply Nat.ltb_lt in h. rewrite (proj2 (Nat.ltb_lt m (S k))) by lia. lia.
      + apply Nat.ltb_ge in h. rewrite (proj2 (Nat.ltb_ge m (S k))) by lia. lia. }
  unfold response. rewrite part. destruct (m <? n) eqn:h; [reflexivity|].
  apply Nat.ltb_ge in h. replace (n-m) with 0 by lia. change (fib 0) with 0. lia.
Qed.

Theorem lucas_kernel f n :
  total (fun i => f i*lucas (n-i)) (S n)+response f n=2*response f (S n).
Proof.
  assert (part : forall k, k<=S n ->
    total (fun i => f i*lucas (n-i)) k + total (fun i => f i*fib (n-i)) k =
    2*total (fun i => f i*fib (S n-i)) k).
  { induction k as [|k ih]; intro h; [reflexivity|]. cbn [total].
    specialize (ih ltac:(lia)). replace (S n-k) with (S (n-k)) by lia.
    pose proof (f_equal (Nat.mul (f k)) (lucas_trace (n-k))). nia. }
  specialize (part (S n) ltac:(lia)). unfold response. cbn [total] in part |- *.
  rewrite !Nat.sub_diag in part |- *. change (fib 0) with 0 in part. nia.
Qed.

Theorem lucas_self_convolution n :
  total (fun i => lucas i*lucas (n-i)) (S n) + S n*fib n=2*(S(S n)*fib (S n)).
Proof. pose proof (lucas_kernel lucas n) as h. now rewrite !lucas_convolution in h. Qed.

Theorem fib_double_lucas n : fib (2*n)=fib n*lucas n.
Proof.
  destruct n as [|j]; [reflexivity|].
  replace (2*S j) with (S(S(j+j))) by lia.
  rewrite even_double,lucas_from_fib,(fib_step j). ring.
Qed.

Theorem fib_lucas_gcd n : Nat.gcd (fib n) (lucas n)=Nat.gcd (fib n) 2.
Proof. destruct n as [|j]; [reflexivity|]. rewrite lucas_from_fib.
  rewrite Nat.gcd_add_diag_r,Nat.mul_comm.
  apply gcd_cancel_factor. rewrite Nat.gcd_comm. apply fib_coprime. Qed.

Local Lemma lucas_size n (hn : 2<=n) : fib n<lucas n /\ 2<lucas n.
Proof. destruct n as [|[|j]]; try lia. rewrite lucas_from_fib.
  pose proof (fib_succ_pos j). pose proof (fib_succ_pos (S j)). lia. Qed.

Theorem lucas_index_rank n (hn : 2<=n) : first_zero_index (lucas n) (2*n).
Proof.
  assert (hit : Nat.divide (lucas n) (fib (2*n))) by (rewrite fib_double_lucas; apply Nat.divide_factor_r).
  split; [lia|]. split; [exact hit|]. intros k pos hk.
  destruct (le_dec (2*n) k) as [done|early]; [exact done|].
  set (g := Nat.gcd (2*n) k).
  assert (hg : 0<g) by (unfold g; destruct (Nat.gcd (2*n) k) eqn:h; [apply Nat.gcd_eq_0 in h|]; lia).
  assert (small : g<2*n) by (pose proof (Nat.divide_pos_le _ _ pos (Nat.gcd_divide_r (2*n) k)); unfold g; lia).
  destruct (Nat.gcd_divide_l (2*n) k) as [s hs]. fold g in hs.
  assert (2<=s) by (destruct s as [|[|s]]; nia).
  assert (half : g<=n) by nia.
  pose proof (proj2 (fib_shared_divisor (2*n) k (lucas n)) (conj hit hk)) as shared. fold g in shared.
  assert (fg : 0<fib g) by (destruct g; [lia|apply fib_succ_pos]).
  pose proof (Nat.divide_pos_le _ _ fg shared). pose proof (fib_monotone _ _ half).
  pose proof (lucas_size n hn). lia.
Qed.

Theorem lucas_dvd_fib_iff n m (hn : 2<=n) : Nat.divide (lucas n) (fib m) <-> Nat.divide (2*n) m.
Proof. apply fib_rank_test,lucas_index_rank,hn. Qed.

Theorem divisor_shift u (h : follows u) d j r (hr : Nat.divide d (fib r))
  (hj : Nat.divide d (u (S j))) : Nat.divide d (u (S j+r)).
Proof. replace (S j+r) with (S (j+r)) by lia. rewrite (addition u h).
  apply Nat.divide_add_r; [apply Nat.divide_mul_l|apply Nat.divide_mul_r]; assumption.
Qed.

Theorem lucas_odd_multiple n k : Nat.divide (lucas n) (lucas (n*(2*k+1))).
Proof.
  destruct n as [|j]; [apply Nat.divide_refl|].
  induction k as [|k ih]; [replace (S j*(2*0+1)) with (S j) by ring; apply Nat.divide_refl|].
  assert (hit : Nat.divide (lucas (S j)) (fib (2*S j))) by (rewrite fib_double_lucas; apply Nat.divide_factor_r).
  replace (S j*(2*k+1)) with (S (S j*(2*k)+j)) in ih by nia.
  replace (S j*(2*S k+1)) with (S (S j*(2*k)+j)+2*S j) by nia.
  exact (divisor_shift lucas (fun _ => eq_refl) _ _ _ hit ih).
Qed.

Theorem lucas_dvd_lucas_iff n m (hn : 2<=n) :
  Nat.divide (lucas n) (lucas m) <-> exists k, m=n*(2*k+1).
Proof.
  split; [intro hit|intros [k ->]; apply lucas_odd_multiple].
  assert (twice : Nat.divide (lucas n) (fib (2*m))) by (rewrite fib_double_lucas; now apply Nat.divide_mul_r).
  apply (lucas_dvd_fib_iff n _ hn) in twice. destruct twice as [s hs].
  assert (ms : m=n*s) by nia.
  pose proof (Nat.div_mod s 2 ltac:(lia)). pose proof (Nat.mod_upper_bound s 2 ltac:(lia)).
  assert (odd : s mod 2=1).
  { destruct (Nat.eq_dec (s mod 2) 1); [assumption|].
    assert (even : Nat.divide (2*n) m) by (exists (s/2); nia).
    apply (lucas_dvd_fib_iff n _ hn) in even.
    pose proof (Nat.gcd_greatest _ _ _ even hit) as shared.
    rewrite fib_lucas_gcd in shared.
    pose proof (Nat.divide_trans _ _ _ shared (Nat.gcd_divide_r (fib m) 2)) as small.
    pose proof (Nat.divide_pos_le (lucas n) 2 ltac:(lia) small). pose proof (lucas_size n hn). lia. }
  exists (s/2). nia.
Qed.

Theorem two_lucas_hits a b m (ha : 2<=a) (hb : 2<=b) :
  (Nat.divide (lucas a) (fib m) /\ Nat.divide (lucas b) (fib m)) <-> Nat.divide (Nat.lcm (2*a) (2*b)) m.
Proof. apply simultaneous_ranks; now apply lucas_index_rank. Qed.

Local Lemma fib_even_index m : Nat.divide 2 (fib m) <-> Nat.divide 3 m.
Proof. apply fib_rank_test,rank_certificate. split; [lia|]. split.
  - exists 1. reflexivity.
  - intros k h. assert (k=1 \/ k=2) by lia. destruct H as [->| ->]; intros [q hq]; cbv [fib seq] in hq; lia.
Qed.

Theorem lucas_even_iff m : Nat.divide 2 (lucas m) <-> Nat.divide 3 m.
Proof. rewrite <- fib_even_index. destruct m as [|j].
  - cbv [lucas fib seq]. split; intro; [apply Nat.divide_0_r|apply Nat.divide_refl].
  - rewrite lucas_from_fib. split; [intros [q hq]; exists (q-fib j); lia|
      intro h; apply Nat.divide_add_r; [apply Nat.divide_factor_l|exact h]].
Qed.

Theorem fib_lucas_gcd_exact m : Nat.gcd (fib m) (lucas m)=if Nat.eqb (m mod 3) 0 then 2 else 1.
Proof. rewrite fib_lucas_gcd,Nat.gcd_comm. rewrite <- Nat.Lcm0.gcd_mod by lia.
  destruct (Nat.eqb (m mod 3) 0) eqn:h.
  - apply Nat.eqb_eq in h. apply Nat.Lcm0.mod_divide in h. apply fib_even_index in h.
    apply Nat.Lcm0.mod_divide in h. rewrite h. reflexivity.
  - apply Nat.eqb_neq in h. assert (p : fib m mod 2<>0).
    { intro hz. apply h,Nat.Lcm0.mod_divide,fib_even_index,Nat.Lcm0.mod_divide,hz. }
    pose proof (Nat.mod_upper_bound (fib m) 2 ltac:(lia)).
    replace (fib m mod 2) with 1 by lia. reflexivity.
Qed.

Theorem lucas_dvd_fib_all n m : Nat.divide (lucas n) (fib m) <->
  (n=0 /\ Nat.divide 3 m) \/ n=1 \/ (2<=n /\ Nat.divide (2*n) m).
Proof. destruct n as [|[|n]].
  - change (lucas 0) with 2. rewrite fib_even_index. intuition lia.
  - change (lucas 1) with 1. split; [tauto|intro; apply Nat.divide_1_l].
  - rewrite lucas_dvd_fib_iff by lia. intuition lia.
Qed.

Theorem lucas_dvd_lucas_all n m : Nat.divide (lucas n) (lucas m) <->
  (n=0 /\ Nat.divide 3 m) \/ n=1 \/ (2<=n /\ exists k, m=n*(2*k+1)).
Proof. destruct n as [|[|n]].
  - change (lucas 0) with 2. rewrite lucas_even_iff. intuition lia.
  - change (lucas 1) with 1. split; [tauto|intro; apply Nat.divide_1_l].
  - rewrite lucas_dvd_lucas_iff by lia. intuition lia.
Qed.

Definition term_prime p := 1<p /\ forall d, Nat.divide d p -> d=1 \/ d=p.

Local Lemma lucas_pos n : 0<lucas n.
Proof.
  assert (pair : forall k, 0<lucas k /\ 0<lucas (S k)).
  { induction k as [|k [a b]]; [cbv [lucas seq]; lia|].
    change (0<lucas (S k) /\ 0<lucas k+lucas (S k)). lia. }
  exact (proj1 (pair n)).
Qed.

Local Lemma lucas_strict i j : 0<i -> i<j -> lucas i<lucas j.
Proof.
  intros pos lt. induction lt as [|j lt ih].
  - destruct i as [|i]; [lia|]. change (lucas (S i)<lucas i+lucas (S i)). pose proof (lucas_pos i). lia.
  - destruct j as [|j]; [lia|]. change (lucas i<lucas j+lucas (S j)). lia.
Qed.

Local Lemma proper_quotient a b : 0<a -> a<b -> Nat.divide a b -> exists q, 2<=q /\ b=a*q.
Proof. intros ha lt [q eq]. exists q. destruct q as [|[|q]]; nia. Qed.

Theorem fib_factor_witness a b (ha : 3<=a) (hb : 2<=b) :
  2<=fib a /\ exists q, 2<=q /\ fib (a*b)=fib a*q.
Proof.
  pose proof (fib_monotone 3 a ha) as big. change (2<=fib a) in big. split; [exact big|].
  apply proper_quotient; [lia| |apply fib_dvd_of_index; exists b; ring].
  destruct a as [|[|j]]; try lia.
  apply Nat.lt_le_trans with (m:=fib (S(S(S j)))).
  - rewrite (fib_step (S j)). pose proof (fib_succ_pos j). lia.
  - apply fib_monotone. nia.
Qed.

Theorem lucas_factor_witness a k (ha : 2<=a) (hk : 0<k) :
  2<=lucas a /\ exists q, 2<=q /\ lucas (a*(2*k+1))=lucas a*q.
Proof. pose proof (lucas_size a ha). split; [lia|]. apply proper_quotient;
  [apply lucas_pos|apply lucas_strict; nia|apply lucas_odd_multiple]. Qed.

Local Lemma prime_blocks_product p x q (hp : term_prime p) (hx : 2<=x) (hq : 2<=q) : p<>x*q.
Proof. intros ->. destruct hp as [_ div]. destruct (div x (Nat.divide_factor_l x q)); nia. Qed.

Theorem fib_prime_index n (hp : term_prime (fib n)) : term_prime n \/ n=4.
Proof.
  destruct (Nat.eq_dec n 4); [now right|]. left.
  assert (hn : 1<n) by (destruct n as [|[|n]]; [destruct hp as [p _]; change (1<0) in p |
    destruct hp as [p _]; change (1<1) in p |]; lia).
  split; [exact hn|]. intros a da. pose proof (Nat.divide_pos_le a n ltac:(lia) da) as le.
  destruct (Nat.eq_dec a n); [now right|]. destruct (Nat.eq_dec a 1); [now left|]. exfalso.
  assert (ha : 2<=a) by (destruct da; nia).
  destruct (proper_quotient a n ltac:(lia) ltac:(lia) da) as [b [hb eq]].
  assert (block : forall x y, 3<=x -> 2<=y -> n=x*y -> False).
  { intros x y hx hy h. destruct (fib_factor_witness x y hx hy) as [big [q [hq e]]].
    rewrite <- h in e. exact (prime_blocks_product _ _ _ hp big hq e). }
  destruct (le_dec 3 a); [apply (block a b); assumption|].
  apply (block b a); nia.
Qed.

Local Lemma binary_odd_part n (pos : 0<n) : exists e k, n=2^e*(2*k+1).
Proof.
  induction n as [n ih] using lt_wf_ind.
  pose proof (Nat.div_mod n 2 ltac:(lia)). pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
  destruct (Nat.eq_dec (n mod 2) 0) as [even|odd].
  - destruct (ih (n/2) ltac:(lia) ltac:(lia)) as [e [k eq]]. exists (S e),k.
    rewrite Nat.pow_succ_r'. nia.
  - exists 0,(n/2). cbn [Nat.pow]. lia.
Qed.

Theorem odd_cofactor_sieve n (hn : 2<=n)
  (exclude : forall a k, 2<=a -> 0<k -> n<>a*(2*k+1)) :
  term_prime n \/ exists e, n=2^e.
Proof.
  destruct (binary_odd_part n ltac:(lia)) as [e [k eq]].
  destruct k as [|k]; [right; exists e; nia|].
  destruct e as [|e].
  - left. split; [lia|]. intros a da. pose proof (Nat.divide_pos_le a n ltac:(lia) da) as le.
    destruct (Nat.eq_dec a n); [now right|]. destruct (Nat.eq_dec a 1); [now left|]. exfalso.
    assert (ha : 2<=a) by (destruct da; nia).
    destruct (proper_quotient a n ltac:(lia) ltac:(lia) da) as [b [hb ab]].
    pose proof (Nat.div_mod b 2 ltac:(lia)). pose proof (Nat.mod_upper_bound b 2 ltac:(lia)).
    assert (odd : b mod 2=1).
    { change (2^0) with 1 in eq. pose proof (f_equal (fun t => t mod 2) ab) as parity.
      cbv beta in parity. rewrite Nat.Div0.mul_mod in parity.
      destruct (Nat.eq_dec (b mod 2) 0) as [zero|ne]; [rewrite zero,Nat.mul_0_r in parity|]; lia. }
    apply (exclude a (b/2)); nia.
  - exfalso. apply (exclude (2^(S e)) (S k)); [rewrite Nat.pow_succ_r'; pose proof (Nat.pow_nonzero 2 e ltac:(lia)); nia|lia|exact eq].
Qed.

Theorem lucas_prime_index n (hp : term_prime (lucas n)) : n=0 \/ term_prime n \/ exists e, n=2^e.
Proof.
  destruct n as [|[|n]]; [now left|right; right; exists 0; reflexivity|].
  right. apply odd_cofactor_sieve; [lia|]. intros a k ha hk eq.
  destruct (lucas_factor_witness a k ha hk) as [big [q [hq h]]]. rewrite <- eq in h.
  exact (prime_blocks_product _ _ _ hp big hq h).
Qed.

Local Lemma prime_by_remainders p : 2<=p ->
  List.forallb (fun d => negb (Nat.eqb (p mod d) 0)) (List.seq 2 (p-2))=true -> term_prime p.
Proof.
  intros hp tst. split; [lia|]. intros d hd. pose proof (Nat.divide_pos_le d p ltac:(lia) hd).
  destruct (Nat.eq_dec d p); [now right|]. destruct (Nat.eq_dec d 1); [now left|]. exfalso.
  assert (inside : List.In d (List.seq 2 (p-2))) by (apply List.in_seq; destruct hd; nia).
  rewrite List.forallb_forall in tst. specialize (tst d inside).
  apply Nat.Lcm0.mod_divide in hd. rewrite hd in tst. discriminate.
Qed.

Theorem prime_index_examples : fib 4=3 /\ term_prime (fib 4) /\ fib 19=37*113 /\
  lucas 23=139*461 /\ lucas 8=47 /\ term_prime (lucas 8).
Proof.
  change (fib 4) with 3. change (lucas 8) with 47.
  split; [reflexivity|]. split; [apply prime_by_remainders; [lia|reflexivity]|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|apply prime_by_remainders; [lia|reflexivity]].
Qed.

Fixpoint dyadic_product k := match k with
  | 0 => 1
  | S i => dyadic_product i * lucas (2^i)
  end.

Theorem fib_dyadic_product k : fib (2^k) = dyadic_product k.
Proof. induction k as [|k ih]; [reflexivity|].
  rewrite Nat.pow_succ_r',fib_double_lucas,ih. reflexivity.
Qed.

Local Lemma dyadic_prefix_dvd i j (lt : i<j) : Nat.divide (lucas (2^i)) (fib (2^j)).
Proof. rewrite fib_dyadic_product. induction lt as [|j lt ih]; cbn [dyadic_product].
  - apply Nat.divide_factor_r.
  - now apply Nat.divide_mul_l.
Qed.

Local Lemma fib_dyadic_coprime_at_index j : Nat.gcd (fib (2^j)) (lucas (2^j))=1.
Proof.
  assert (rem : forall n, 2^n mod 3=1 \/ 2^n mod 3=2).
  { induction n as [|n ih]; [now left|].
    rewrite Nat.pow_succ_r',Nat.Div0.mul_mod. destruct ih as [->| ->]; cbn; auto. }
  rewrite fib_lucas_gcd_exact. destruct (rem j) as [->| ->]; reflexivity.
Qed.

Theorem lucas_dyadic_coprime i j (lt : i<j) : Nat.gcd (lucas (2^i)) (lucas (2^j))=1.
Proof.
  pose proof (fib_dyadic_coprime_at_index j) as cop.
  apply Nat.divide_1_r.
  eapply Nat.divide_trans with (m:=Nat.gcd (fib (2^j)) (lucas (2^j)));
    [apply Nat.gcd_greatest|rewrite cop; apply Nat.divide_refl].
  - eapply Nat.divide_trans; [apply Nat.gcd_divide_l|now apply dyadic_prefix_dvd].
  - apply Nat.gcd_divide_r.
Qed.

Local Lemma term_has_prime m (hm : 1<m) : exists p, term_prime p /\ Nat.divide p m.
Proof.
  induction m as [m ih] using lt_wf_ind.
  set (divides := fun d => Nat.eqb (m mod d) 0).
  destruct (List.find divides (List.seq 2 (m-2))) as [d|] eqn:found.
  - apply List.find_some in found. destruct found as [inside yes].
    apply List.in_seq in inside. unfold divides in yes. apply Nat.eqb_eq,Nat.Lcm0.mod_divide in yes.
    destruct (ih d ltac:(lia) ltac:(lia)) as [p [hp hit]].
    exists p. split; [exact hp|eapply Nat.divide_trans; eassumption].
  - exists m. split; [|apply Nat.divide_refl]. apply prime_by_remainders; [lia|].
    apply List.forallb_forall. intros d inside. apply Bool.negb_true_iff.
    exact (List.find_none divides _ found d inside).
Qed.

Theorem lucas_dyadic_new_prime j (hj : 0<j) :
  exists p, term_prime p /\ Nat.divide p (lucas (2^j)) /\
    forall i, i<j -> ~ Nat.divide p (lucas (2^i)).
Proof.
  assert (big : 2 <= 2^j) by (change (2^1 <= 2^j); apply Nat.pow_le_mono_r; lia).
  pose proof (lucas_size _ big). destruct (term_has_prime (lucas (2^j)) ltac:(lia)) as [p [hp hit]].
  exists p. split; [exact hp|]. split; [exact hit|].
  intros i lt prev. pose proof (Nat.gcd_greatest _ _ _ prev hit) as both.
  rewrite lucas_dyadic_coprime in both by exact lt. apply Nat.divide_1_r in both. destruct hp. lia.
Qed.

Theorem lucas_dyadic_primes_unbounded B :
  exists j p, B<p /\ term_prime p /\ Nat.divide p (lucas (2^j)).
Proof.
  set (above := exists j p, B<p /\ term_prime p /\ Nat.divide p (lucas (2^j))).
  assert (collect : forall n, above \/ exists xs, length xs=n /\ List.NoDup xs /\
    List.incl xs (List.seq 0 (S B)) /\
    forall p, List.In p xs -> exists i, i<=n /\ Nat.divide p (lucas (2^i))).
  { induction n as [|n [yes|[xs [len [nodup [bound earlier]]]]]].
    - right. exists nil. split; [reflexivity|]. split; [apply List.NoDup_nil|]. split; intros q inside; inversion inside.
    - now left.
    - destruct (lucas_dyadic_new_prime (S n) ltac:(lia)) as [p [hp [hit fresh]]].
      destruct (le_gt_dec p B) as [low|high]; [|left; exists (S n),p; tauto].
      right. exists (p::xs)%list. split; [simpl; lia|]. split.
      + constructor; [|exact nodup]. intro old. destruct (earlier p old) as [i [le div]].
        exact (fresh i ltac:(lia) div).
      + split.
        * intros q [<-|old]; [apply List.in_seq; lia|now apply bound].
        * intros q [<-|old]; [exists (S n); split; [lia|exact hit]|].
          destruct (earlier q old) as [i [le div]]. exists i. split; [lia|exact div]. }
  destruct (collect (S(S B))) as [yes|[xs [len [nd [incl _]]]]]; [exact yes|].
  pose proof (List.NoDup_incl_length nd incl). rewrite List.length_seq in H. lia.
Qed.

Local Lemma prime_power_step p k g (hp : term_prime p) (div : Nat.divide g (p^(S k))) :
  g=p^(S k) \/ Nat.divide g (p^k).
Proof.
  destruct div as [q eq]. destruct hp as [big prime].
  destruct (prime (Nat.gcd q p) (Nat.gcd_divide_r _ _)) as [cop|full].
  - assert (unit : forall e, Nat.divide q (p^e) -> q=1).
    { induction e as [|e ih]; [apply Nat.divide_1_r|].
      rewrite Nat.pow_succ_r'. intro h. apply ih. exact (Nat.gauss _ _ _ h cop). }
    assert (dq : Nat.divide q (p^(S k))) by (exists g; nia).
    specialize (unit _ dq). left. nia.
  - assert (pq : Nat.divide p q) by (rewrite <- full at 1; apply Nat.gcd_divide_l).
    destruct pq as [s qs]. right. exists s. rewrite Nat.pow_succ_r' in eq. nia.
Qed.

Theorem prime_power_rank_iff p k d (hp : term_prime p) :
  first_zero_index d (p^(S k)) <-> Nat.divide d (fib (p^(S k))) /\ ~Nat.divide d (fib (p^k)).
Proof.
  assert (pos : 0<p^k) by (pose proof (Nat.pow_nonzero p k ltac:(destruct hp; lia)); lia).
  assert (grow : p^k<p^(S k)) by (rewrite Nat.pow_succ_r'; destruct hp; nia).
  split.
  - intros [_ [hit least]]. split; [exact hit|]. intro low. specialize (least _ pos low). lia.
  - intros [hit miss]. split; [lia|]. split; [exact hit|]. intros m hm other.
    set (g := Nat.gcd (p^(S k)) m).
    pose proof (proj2 (fib_shared_divisor _ _ d) (conj hit other)) as shared. fold g in shared.
    destruct (prime_power_step p k g hp (Nat.gcd_divide_l _ _)) as [same|small].
    + pose proof (Nat.divide_pos_le g m hm (Nat.gcd_divide_r _ _)). lia.
    + exfalso. apply miss. eapply Nat.divide_trans; [exact shared|now apply fib_dvd_of_index].
Qed.

Theorem dyadic_divisor_rank j d (hd : 1<d) (div : Nat.divide d (lucas (2^j))) :
  first_zero_index d (2^(S j)).
Proof.
  apply prime_power_rank_iff.
  - apply prime_by_remainders; [lia|reflexivity].
  - split.
    + rewrite Nat.pow_succ_r',fib_double_lucas. now apply Nat.divide_mul_r.
    + intro low. pose proof (Nat.gcd_greatest _ _ _ low div) as both.
      rewrite fib_dyadic_coprime_at_index in both. apply Nat.divide_1_r in both. lia.
Qed.

Theorem dyadic_divisor_hits j d m (hd : 1<d) (div : Nat.divide d (lucas (2^j))) :
  Nat.divide d (fib m) <-> Nat.divide (2^(S j)) m.
Proof. apply fib_rank_test,dyadic_divisor_rank; assumption. Qed.

Theorem dyadic_fib_gcd j m : Nat.gcd (lucas (2^j)) (fib m)=
    if Nat.eqb (m mod (2^(S j))) 0 then lucas (2^j) else 1.
Proof.
  destruct (Nat.eqb (m mod (2^(S j))) 0) eqn:test.
  - apply Nat.eqb_eq,Nat.Lcm0.mod_divide in test. apply Nat.gcd_unique with (n:=lucas (2^j)) (m:=fib m).
    + apply Nat.divide_refl.
    + eapply Nat.divide_trans; [|apply fib_dvd_of_index; exact test].
      rewrite Nat.pow_succ_r',fib_double_lucas. apply Nat.divide_factor_r.
    + intros; assumption.
  - apply Nat.eqb_neq in test. set (g:=Nat.gcd (lucas (2^j)) (fib m)).
    assert (pos : 0<g) by (unfold g; destruct (Nat.gcd _ _) eqn:z; [apply Nat.gcd_eq_0 in z; pose proof (lucas_pos (2^j))|]; lia).
    destruct (Nat.eq_dec g 1); [assumption|]. exfalso. apply test,Nat.Lcm0.mod_divide.
    apply (proj1 (dyadic_divisor_hits j g m ltac:(lia) (Nat.gcd_divide_l _ _))).
    apply Nat.gcd_divide_r.
Qed.

Theorem dyadic_prime_rank_exists j (hj : 0<j) :
  exists p, term_prime p /\ Nat.divide p (lucas (2^j)) /\ first_zero_index p (2^(S j)).
Proof. destruct (lucas_dyadic_new_prime j hj) as [p [hp [div _]]].
  exists p. split; [exact hp|]. split; [exact div|]. apply dyadic_divisor_rank; [exact (proj1 hp)|exact div].
Qed.

Theorem dyadic_lucas_hits j d m (hd : 1<d) (div : Nat.divide d (lucas (2^j))) :
  Nat.divide d (lucas m) <-> Nat.divide (2^j) m /\ ~Nat.divide (2^(S j)) m.
Proof.
  split.
  - intro hit. assert (double : Nat.divide d (fib (2*m))) by (rewrite fib_double_lucas; now apply Nat.divide_mul_r).
    apply (dyadic_divisor_hits j d _ hd div) in double. destruct double as [s eq].
    split; [exists s; rewrite Nat.pow_succ_r' in eq; nia|].
    intro full. apply (dyadic_divisor_hits j d _ hd div) in full.
    pose proof (Nat.gcd_greatest _ _ _ full hit) as common. rewrite fib_lucas_gcd in common.
    pose proof (Nat.divide_trans _ _ _ common (Nat.gcd_divide_r (fib m) 2)) as small.
    pose proof (Nat.divide_pos_le d 2 ltac:(lia) small). assert (d=2) by lia. subst d.
    pose proof (proj2 (fib_even_index _) (proj1 (lucas_even_iff _) div)) as evenfib.
    pose proof (Nat.gcd_greatest _ _ _ evenfib div) as both.
    rewrite fib_dyadic_coprime_at_index in both. apply Nat.divide_1_r in both. lia.
  - intros [[s eq] miss]. assert (odd : s mod 2=1).
    { pose proof (Nat.div_mod s 2 ltac:(lia)). pose proof (Nat.mod_upper_bound s 2 ltac:(lia)).
      destruct (Nat.eq_dec (s mod 2) 1); [assumption|]. exfalso. apply miss. exists (s/2).
      rewrite Nat.pow_succ_r'. nia. }
    pose proof (Nat.div_mod s 2 ltac:(lia)).
    replace m with (2^j*(2*(s/2)+1)) by nia.
    eapply Nat.divide_trans; [exact div|apply lucas_odd_multiple].
Qed.

Theorem dyadic_lucas_gcd j m : Nat.gcd (lucas (2^j)) (lucas m) =
  if andb (Nat.eqb (m mod (2^j)) 0) (negb (Nat.eqb (m mod (2^(S j))) 0)) then lucas (2^j) else 1.
Proof.
  set (a:=lucas (2^j)). pose proof (lucas_pos (2^j)) as pos. fold a in pos.
  assert (idx : andb (Nat.eqb (m mod (2^j)) 0) (negb (Nat.eqb (m mod (2^(S j))) 0))=true <->
                Nat.divide (2^j) m /\ ~Nat.divide (2^(S j)) m).
  { rewrite Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_eq,Nat.eqb_neq. rewrite !Nat.Lcm0.mod_divide. tauto. }
  destruct (andb _ _) eqn:test.
  - apply Nat.divide_gcd_iff. destruct (Nat.eq_dec a 1) as [->|neq]; [apply Nat.divide_1_l|].
    apply (proj2 (dyadic_lucas_hits j a m ltac:(lia) (Nat.divide_refl a))),idx; reflexivity.
  - set (g:=Nat.gcd a (lucas m)).
    assert (gp : 0<g) by (unfold g; destruct (Nat.gcd _ _) eqn:z; [apply Nat.gcd_eq_0 in z|]; lia).
    destruct (Nat.eq_dec g 1); [assumption|]. exfalso.
    assert (yes := proj1 (dyadic_lucas_hits j g m ltac:(lia) (Nat.gcd_divide_l _ _)) (Nat.gcd_divide_r _ _)).
    apply idx in yes. discriminate.
Qed.

Local Lemma trace_flip n :
  lucas n*fib (S n)+lucas (S n)*fib (S(S n))=
  (fib n^2+fib (S n)^2)+(fib (S n)^2+fib (S(S n))^2).
Proof. rewrite (lucas_from_fib n),(fib_step n). pose proof (f_equal (Nat.mul (fib (S n))) (lucas_trace n)).
  rewrite !Nat.pow_2_r. nia. Qed.

Theorem lucas_signed_double k :
  lucas (2*k)*fib (S (2*k))=fib (S(2*(2*k)))+1 /\
  lucas (S(2*k))*fib (S(S(2*k)))+1=fib (S(2*(S(2*k)))).
Proof.
  replace (2*(2*k)) with (2*k+2*k) by lia. replace (2*(S(2*k))) with (S(2*k)+S(2*k)) by lia.
  rewrite !odd_double. induction k as [|k [a b]]; [split; reflexivity|].
  replace (2*S k) with (S(S(2*k))) by lia.
  pose proof (trace_flip (S(2*k))). pose proof (trace_flip (S(S(2*k)))). split; lia.
Qed.

Theorem dyadic_negative_multiplier j d (hj : 0<j) (div : Nat.divide d (lucas (2^j))) :
  Nat.divide d (fib (S(2^(S j)))+1).
Proof. destruct j as [|k]; [lia|]. rewrite !Nat.pow_succ_r' in *.
  rewrite <- (proj1 (lucas_signed_double (2^k))). now apply Nat.divide_mul_l.
Qed.

Definition fib_return d t := Nat.divide d (fib t) /\ fib (S t) mod d=1 mod d.
Definition least_fib_period d t := 0<t /\ fib_return d t /\ forall m, 0<m -> fib_return d m -> t<=m.

Theorem fib_sign_reversal d r (hit : Nat.divide d (fib r)) (neg : Nat.divide d (fib (S r)+1)) n :
  Nat.divide d (fib (r+n)+fib n).
Proof.
  assert (pair : forall i, Nat.divide d (fib (r+i)+fib i) /\ Nat.divide d (fib (r+S i)+fib (S i))).
  { induction i as [|i [a b]].
    - replace (r+0) with r by lia. replace (r+S 0) with (S r) by lia. change (Nat.divide d (fib r+0) /\ Nat.divide d (fib (S r)+1)).
      now rewrite Nat.add_0_r.
    - split; [exact b|]. rewrite !Nat.add_succ_r, !fib_step. rewrite Nat.add_succ_r in b.
      replace (fib (r+i)+fib (S (r+i))+(fib i+fib (S i)))
        with ((fib (r+i)+fib i)+(fib (S(r+i))+fib (S i))) by ring.
      now apply Nat.divide_add_r. }
  exact (proj1 (pair n)).
Qed.

Theorem positive_rank_period d r (first : first_zero_index d r) (pos : fib (S r) mod d=1 mod d) :
  least_fib_period d r.
Proof. destruct first as [hr [hit least]]. split; [exact hr|]. split; [now split|].
  intros m hm [h _]. now apply least. Qed.

Theorem double_sign_return d t (hd : 2<d) (hit : Nat.divide d (fib t))
  (neg : Nat.divide d (fib (S t)+1)) : fib_return d (2*t) /\ ~fib_return d t.
Proof.
  pose proof (fib_sign_reversal _ _ hit neg (S t)) as rev.
  replace (t+S t) with (S(2*t)) in rev by lia.
  pose proof (Nat.divide_sub_r _ _ _ rev neg) as diff.
  replace (fib (S(2*t))+fib (S t)-(fib (S t)+1)) with (fib (S(2*t))-1) in diff by lia.
  split.
  - split.
    + eapply Nat.divide_trans; [exact hit|apply fib_dvd_of_index; exists 2; reflexivity].
    + destruct diff as [s eq]. pose proof (fib_succ_pos (2*t)).
      replace (fib (S(2*t))) with (1+s*d) by lia. now rewrite Nat.Div0.mod_add.
  - intros [_ unit]. apply Nat.Lcm0.mod_divide in neg.
    rewrite (Nat.Div0.add_mod (fib (S t)) 1 d),unit in neg.
    rewrite (Nat.mod_small 1 d ltac:(lia)),Nat.mod_small in neg by lia. lia.
Qed.

Theorem negative_rank_period d r (hd : 2<d) (first : first_zero_index d r)
  (neg : Nat.divide d (fib (S r)+1)) : least_fib_period d (2*r).
Proof.
  pose proof (proj1 first) as hr.
  destruct (double_sign_return d r hd (proj1 (proj2 first)) neg) as [returned miss].
  split; [lia|]. split; [exact returned|]. intros m hm ret.
  destruct (proj1 (fib_rank_test _ _ first m) (proj1 ret)) as [s eq].
  destruct s as [|[|s]]; [nia| |nia].
  assert (m=r) by nia. rewrite H in ret. contradiction.
Qed.

Theorem lucas_modulus_period n (hn : 2<=n) :
  least_fib_period (lucas n) (if Nat.even n then 4*n else 2*n).
Proof.
  destruct (Nat.even n) eqn:e.
  - apply Nat.even_spec in e. destruct e as [k ->].
    replace (4*(2*k)) with (2*(2*(2*k))) by lia. apply negative_rank_period.
    + exact (proj2 (lucas_size _ hn)).
    + now apply lucas_index_rank.
    + rewrite <- (proj1 (lucas_signed_double k)). apply Nat.divide_factor_l.
  - assert (o : Nat.Odd n) by (apply Nat.odd_spec; rewrite <- Nat.negb_even; now rewrite e).
    destruct o as [k eq]. replace n with (S(2*k)) in * by lia.
    apply positive_rank_period; [now apply lucas_index_rank|].
    rewrite <- (proj2 (lucas_signed_double k)). rewrite Nat.add_comm,Nat.mul_comm,Nat.Div0.mod_add. reflexivity.
Qed.

Theorem dyadic_divisor_period j d (hj : 0<j) (hd : 1<d) (div : Nat.divide d (lucas (2^j))) :
  least_fib_period d (2^(S(S j))).
Proof.
  assert (not_two : d<>2).
  { intros ->. pose proof (proj2 (fib_even_index _) (proj1 (lucas_even_iff _) div)) as evenfib.
    pose proof (Nat.gcd_greatest _ _ _ evenfib div) as both.
    rewrite fib_dyadic_coprime_at_index in both. apply Nat.divide_1_r in both. lia. }
  rewrite Nat.pow_succ_r'. apply negative_rank_period; [lia|now apply dyadic_divisor_rank|now apply dyadic_negative_multiplier].
Qed.

Theorem fib_return_shift d t (ret : fib_return d t) n : fib (t+n) mod d=fib n mod d.
Proof.
  destruct ret as [hit unit]. apply Nat.Lcm0.mod_divide in hit.
  assert (pair : forall i, fib (t+i) mod d=fib i mod d /\ fib (t+S i) mod d=fib (S i) mod d).
  { induction i as [|i [a b]].
    - replace (t+0) with t by lia. replace (t+S 0) with (S t) by lia.
      change (fib t mod d=0 mod d /\ fib (S t) mod d=1 mod d). rewrite Nat.Div0.mod_0_l. auto.
    - split; [exact b|]. rewrite !Nat.add_succ_r, !fib_step. rewrite Nat.add_succ_r in b.
      rewrite (Nat.Div0.add_mod (fib (t+i))),a,b. symmetry. apply Nat.Div0.add_mod. }
  exact (proj1 (pair n)).
Qed.

Theorem fib_period_test d t (period : least_fib_period d t) m : fib_return d m <-> Nat.divide t m.
Proof.
  destruct period as [ht [ret least]].
  assert (shift : forall k n, fib (t*k+n) mod d=fib n mod d).
  { induction k as [|k ih]; intro n; [now rewrite Nat.mul_0_r,Nat.add_0_l|].
    replace (t*S k+n) with (t+(t*k+n)) by nia. rewrite (fib_return_shift d t ret),ih. reflexivity. }
  set (a:=m mod t). pose proof (Nat.div_mod m t ltac:(lia)) as eq. fold a in eq.
  assert (f : fib m mod d=fib a mod d) by (rewrite eq at 1; apply shift).
  assert (g : fib (S m) mod d=fib (S a) mod d) by (replace (S m) with (t*(m/t)+S a) by lia; apply shift).
  split.
  - intros [hit unit]. apply Nat.Lcm0.mod_divide in hit.
    assert (reduced : fib_return d a) by (split; [apply Nat.Lcm0.mod_divide|]; congruence).
    apply Nat.Lcm0.mod_divide. change (a=0).
    destruct (Nat.eq_dec a 0); [assumption|]. pose proof (least a ltac:(lia) reduced).
    pose proof (Nat.mod_upper_bound m t ltac:(lia)). unfold a in *. lia.
  - intro div. apply Nat.Lcm0.mod_divide in div. change (a=0) in div.
    rewrite div in f,g. change (fib m mod d=0 mod d) in f. change (fib (S m) mod d=1 mod d) in g.
    split; [apply Nat.Lcm0.mod_divide; now rewrite f,Nat.Div0.mod_0_l|exact g].
Qed.

Theorem lucas_modulus_period_all n : least_fib_period (lucas n)
  (match n with 0 => 3 | 1 => 1 | _ => if Nat.even n then 4*n else 2*n end).
Proof. destruct n as [|[|n]].
  - change (least_fib_period 2 3). apply positive_rank_period; [|reflexivity].
    split; [lia|]. split; [exists 1; reflexivity|].
    intros m hm div. apply fib_even_index in div. exact (Nat.divide_pos_le 3 m hm div).
  - change (least_fib_period 1 1). split; [lia|]. split; [split; [exists 1; reflexivity|reflexivity]|lia].
  - apply lucas_modulus_period. lia.
Qed.

Theorem period_from_return d t (pos : 0<t) (ret : fib_return d t) :
  exists q, least_fib_period d q /\ Nat.divide q t.
Proof.
  assert (dec : forall m, {fib_return d m}+{~fib_return d m}).
  { intro m. unfold fib_return. destruct (Nat.eq_dec (fib m mod d) 0);
    destruct (Nat.eq_dec (fib (S m) mod d) (1 mod d)); try (right; intros [a b]; apply Nat.Lcm0.mod_divide in a; congruence).
    left. split; [now apply Nat.Lcm0.mod_divide|assumption]. }
  assert (scan : forall n, (exists q, least_fib_period d q) \/
    forall m, 0<m -> m<=n -> ~fib_return d m).
  { induction n as [|n [found|none]]; [right; intros; lia|now left|].
    destruct (dec (S n)) as [yes|no].
    - left. exists (S n). split; [lia|]. split; [exact yes|].
      intros m hm h. destruct (le_dec m n); [exfalso; exact (none m hm l h)|lia].
    - right. intros m hm le hit. destruct (Nat.eq_dec m (S n)) as [->|neq]; [contradiction|exact (none m hm ltac:(lia) hit)]. }
  destruct (scan t) as [[q per]|none]; [exists q; split; [exact per|now apply (fib_period_test _ _ per)]|].
  exfalso. exact (none t pos (Nat.le_refl t) ret).
Qed.

Theorem prime_power_period_certificate d r p k (first : first_zero_index d r) (hp : term_prime p) :
  least_fib_period d (r*p^(S k)) <-> fib_return d (r*p^(S k)) /\ ~fib_return d (r*p^k).
Proof.
  pose proof (proj1 first) as hr. pose proof (proj1 hp) as big.
  assert (pk : 0<p^k) by (pose proof (Nat.pow_nonzero p k ltac:(lia)); lia).
  assert (lo : 0<r*p^k) by nia.
  assert (grow : r*p^k<r*p^(S k)) by (rewrite Nat.pow_succ_r'; nia).
  split.
  - intros [_ [ret least]]. split; [exact ret|]. intro h. specialize (least _ lo h). lia.
  - intros [hit miss]. destruct (period_from_return d (r*p^(S k)) ltac:(lia) hit) as [q [per [s sq]]].
    pose proof (proj1 (fib_rank_test _ _ first q) (proj1 (proj1 (proj2 per)))) as [b eq].
    assert (div : Nat.divide b (p^(S k))) by (exists s; nia).
    destruct (prime_power_step p k b hp div) as [all|[v sub]].
    + replace (r*p^(S k)) with q by nia. exact per.
    + exfalso. apply miss,(fib_period_test _ _ per). exists v. nia.
Qed.

Local Lemma double_balance n :
  fib n*lucas (S n)+lucas n*fib (S n)=2*fib (S(2*n)).
Proof. replace (2*n) with (n+n) by lia. rewrite odd_double,lucas_from_fib,!Nat.pow_2_r.
  pose proof (f_equal (Nat.mul (fib (S n))) (lucas_trace n)). nia. Qed.

Theorem fib_signed_double k :
  fib (S(2*(2*k)))=fib (2*k)*lucas (S(2*k))+1 /\
  fib (S(2*(S(2*k))))+1=fib (S(2*k))*lucas (S(S(2*k))).
Proof. destruct (lucas_signed_double k) as [e o].
  pose proof (double_balance (2*k)). pose proof (double_balance (S(2*k))). lia. Qed.

Theorem fib_first_hit_successor n (hn : 4<=n) :
  fib (S n) mod fib n=fib (n-1) /\ 1<fib (n-1) /\ fib (n-1)<fib n.
Proof. destruct n as [|[|[|[|j]]]]; try lia. rewrite Nat.sub_1_r. cbn [Nat.pred].
  pose proof (fib_monotone 3 (S(S(S j))) ltac:(lia)) as big. change (2<=fib (S(S(S j)))) in big.
  assert (lt : fib (S(S(S j)))<fib (S(S(S(S j))))) by (rewrite (fib_step (S(S j))); pose proof (fib_succ_pos (S j)); lia).
  split; [|lia]. rewrite (fib_step (S(S(S j)))).
  rewrite <- (Nat.mul_1_l (fib (S(S(S(S j)))))) at 1. rewrite Nat.Div0.mod_add. now apply Nat.mod_small.
Qed.

Theorem fib_modulus_period n (hn : 4<=n) :
  least_fib_period (fib n) (if Nat.even n then 2*n else 4*n).
Proof.
  pose proof (fib_index_rank n ltac:(lia)) as first.
  destruct (fib_first_hit_successor n hn) as [res [lo lt]].
  assert (two : term_prime 2) by (apply prime_by_remainders; [lia|reflexivity]).
  assert (twice : Nat.divide (fib n) (fib (2*n))) by (apply fib_dvd_of_index; exists 2; reflexivity).
  destruct (Nat.even n) eqn:e.
  - replace (2*n) with (n*2^1) by (cbn; lia). apply (proj2 (prime_power_period_certificate _ _ _ 0 first two)).
    split.
    + replace (n*2^1) with (2*n) by (cbn; lia). split; [exact twice|].
      apply Nat.even_spec in e. destruct e as [k ->]. rewrite (proj1 (fib_signed_double k)).
      rewrite Nat.add_comm,Nat.mul_comm,Nat.Div0.mod_add. reflexivity.
    + replace (n*2^0) with n by (cbn; lia). intros [_ unit]. rewrite res,Nat.mod_small in unit by lia. lia.
  - assert (o : Nat.Odd n) by (apply Nat.odd_spec; rewrite <- Nat.negb_even; now rewrite e).
    destruct o as [k eq]. assert (idx : n=S(2*k)) by lia.
    assert (neg : Nat.divide (fib n) (fib (S(2*n))+1)) by (rewrite idx,(proj2 (fib_signed_double k)); apply Nat.divide_factor_l).
    pose proof (double_sign_return (fib n) (2*n) ltac:(lia) twice neg) as [ret miss].
    replace (4*n) with (n*2^2) by (cbn; lia). apply (proj2 (prime_power_period_certificate _ _ _ 1 first two)).
    replace (n*2^2) with (2*(2*n)) by (cbn; lia). replace (n*2^1) with (2*n) by (cbn; lia). tauto.
Qed.

Theorem fib_modulus_period_all n t : least_fib_period (fib n) t <->
  0<n /\ t=(if Nat.leb n 2 then 1 else if Nat.eqb n 3 then 3 else if Nat.even n then 2*n else 4*n).
Proof.
  destruct (Nat.eq_dec n 0) as [->|nz].
  - split; [|lia]. intros [pos [[hit _] _]]. change (Nat.divide 0 (fib t)) in hit.
    destruct hit as [q eq]. destruct t; [lia|]. pose proof (fib_succ_pos t). nia.
  - set (p:=if Nat.leb n 2 then 1 else if Nat.eqb n 3 then 3 else if Nat.even n then 2*n else 4*n).
    assert (per : least_fib_period (fib n) p).
    { unfold p. destruct (Nat.leb n 2) eqn:small.
      - apply Nat.leb_le in small. assert (n=1 \/ n=2) by lia. destruct H as [->| ->]; exact (lucas_modulus_period_all 1).
      - apply Nat.leb_gt in small. destruct (Nat.eqb n 3) eqn:three.
        + apply Nat.eqb_eq in three. subst n. exact (lucas_modulus_period_all 0).
        + apply Nat.eqb_neq in three. apply fib_modulus_period. lia. }
    split; [|intros [_ ->]; exact per]. intros [ht [hit mt]]. destruct per as [hp [ret mp]].
    pose proof (mt p hp ret). pose proof (mp t ht hit). lia.
Qed.

Theorem lucas_fib_add_coordinates m n :
  2*lucas (m+n)=lucas m*lucas n+5*fib m*fib n /\
  2*fib (m+n)=fib m*lucas n+lucas m*fib n.
Proof.
  induction n as [n ih] using (well_founded_induction lt_wf).
  destruct n as [|[|n]].
  - rewrite Nat.add_0_r. change (2*lucas m=lucas m*2+5*fib m*0 /\
      2*fib m=fib m*2+lucas m*0). split; ring.
  - rewrite Nat.add_1_r. change (2*lucas (S m)=lucas m*1+5*fib m*1 /\
      2*fib (S m)=fib m*1+lucas m*1).
    rewrite lucas_from_fib. pose proof (lucas_trace m). lia.
  - destruct (ih n ltac:(lia)) as [a b]. destruct (ih (S n) ltac:(lia)) as [c d].
    rewrite !Nat.add_succ_r in *. change (2*(lucas (m+n)+lucas (S (m+n)))=
      lucas m*(lucas n+lucas (S n))+5*fib m*(fib n+fib (S n)) /\
      2*(fib (m+n)+fib (S (m+n)))=fib m*(lucas n+lucas (S n))+lucas m*(fib n+fib (S n))).
    split; nia.
Qed.

Theorem fib_multiple_expansion m k : exists a b,
  2^(S k)*lucas (m*S k)=2*lucas m^(S k)+fib m^2*a /\
  2^(S k)*fib (m*S k)=2*S k*fib m*lucas m^k+fib m^3*b.
Proof.
  induction k as [|k [a [b [la fb]]]].
  - exists 0,0. rewrite Nat.mul_1_r. cbn [Nat.pow]. split; ring.
  - exists (lucas m*a+5*(2*S k*lucas m^k+fib m^2*b)), (a+lucas m*b).
    destruct (lucas_fib_add_coordinates (m*S k) m) as [al af].
    replace (m*S (S k)) with (m*S k+m) by ring.
    replace (2^S(S k)) with (2^(S k)*2) by (change (2^(S k)*2=2*2^(S k)); ring).
    rewrite <- !Nat.mul_assoc,al,af.
    set (c:=2^S k) in *. set (z:=lucas m) in *. set (f:=fib m) in *.
    set (x:=lucas (m*S k)) in *. set (y:=fib (m*S k)) in *.
    change (c*(x*z+5*y*f)=2*(z*(z*z^k))+f^2*(z*a+5*(2*(S k*z^k)+f^2*b)) /\
      c*(y*z+x*f)=2*(S(S k)*(f*(z*z^k)))+f^3*(a+z*b)).
    change (c*x=2*(z*z^k)+f^2*a) in la.
    set (w:=z^k) in *. clearbody c z f x y w. split.
    + replace (c*(x*z+5*y*f)) with (c*x*z+5*(c*y)*f) by ring. rewrite la,fb. cbn [Nat.pow]. ring.
    + replace (c*(y*z+x*f)) with (c*y*z+(c*x)*f) by ring. rewrite la,fb. cbn [Nat.pow]. ring.
Qed.

Local Lemma lte_coprime p h z (prime : term_prime p) (small : Nat.divide h (p^2))
  (unit : ~Nat.divide p z) : Nat.gcd h z=1.
Proof.
  set (g:=Nat.gcd h z).
  assert (div : Nat.divide g (p^2)) by (eapply Nat.divide_trans; [apply Nat.gcd_divide_l|exact small]).
  assert (nz : ~Nat.divide p g) by (intro a; apply unit; eapply Nat.divide_trans; [exact a|apply Nat.gcd_divide_r]).
  destruct (prime_power_step p 1 g prime div) as [all|one].
  - exfalso. apply nz. rewrite all. apply Nat.divide_factor_l.
  - rewrite Nat.pow_1_r in one. destruct ((proj2 prime) g one); [assumption|subst g; apply False_ind; apply nz; rewrite H; apply Nat.divide_refl].
Qed.

Local Lemma lte_cancel_power h z (cop : Nat.gcd h z=1) k x :
  Nat.divide h (z^k*x) <-> Nat.divide h x.
Proof.
  split; [|apply Nat.divide_mul_r]. induction k as [|k ih].
  - now rewrite Nat.mul_1_l.
  - rewrite Nat.pow_succ_r', <-Nat.mul_assoc. intro d. apply ih, (Nat.gauss h z _ d cop).
Qed.

Theorem fib_quotient_square_test p m k h (prime : term_prime p) (hp : 2<p)
  (hm : 0<m) (hit : Nat.divide p (fib m)) (dh : Nat.divide h (p^2)) :
  Nat.divide h (fib (m*k)/fib m) <-> Nat.divide h k.
Proof.
  destruct k as [|k].
  - rewrite Nat.mul_0_r. change (Nat.divide h (0/fib m) <-> Nat.divide h 0).
    rewrite Nat.Div0.div_0_l. reflexivity.
  - set (f:=fib m). set (z:=lucas m). set (q:=fib (m*S k)/f).
    assert (pos : 0<f) by (unfold f; destruct m; [lia|apply fib_succ_pos]).
    assert (eq : q*f=fib (m*S k)).
    { unfold q. rewrite Nat.mul_comm. symmetry. apply Nat.Div0.div_exact, Nat.Lcm0.mod_divide, fib_dvd_of_index, Nat.divide_factor_l. }
    destruct (fib_multiple_expansion m k) as [a [b [_ hb]]]. fold z f in hb.
    assert (scaled : 2^S k*q=2*S k*z^k+f^2*b).
    { apply Nat.mul_cancel_r with (p:=f); [lia|].
      replace (2^S k*q*f) with (2^S k*(q*f)) by ring. rewrite eq,hb. cbn [Nat.pow].
      ring. }
    assert (cp : Nat.gcd h 2=1).
    { apply (lte_coprime p h 2 prime dh). intro bad; pose proof (Nat.divide_pos_le p 2 ltac:(lia) bad); lia. }
    assert (cz : Nat.gcd h z=1).
    { apply (lte_coprime p h z prime dh). intro bad.
      pose proof (Nat.gcd_greatest (fib m) (lucas m) p hit bad) as g.
      rewrite fib_lucas_gcd in g. pose proof (Nat.divide_trans _ _ _ g (Nat.gcd_divide_r (fib m) 2)) as d.
      pose proof (Nat.divide_pos_le p 2 ltac:(lia) d); lia. }
    assert (err : Nat.divide h (f^2*b)).
    { apply Nat.divide_mul_l. eapply Nat.divide_trans; [exact dh|].
      destruct hit as [u hu]. unfold f. rewrite hu. exists (u^2). cbn [Nat.pow]; ring. }
    rewrite <- (lte_cancel_power h 2 cp (S k) q), scaled.
    replace (2*S k*z^k) with (z^k*(2*S k)) by ring.
    assert (cut : forall x, Nat.divide h (x+f^2*b) <-> Nat.divide h x).
    { intro x. rewrite Nat.add_comm. split; [apply Nat.divide_add_cancel_r,err|intro t; apply Nat.divide_add_r; assumption]. }
    rewrite cut,lte_cancel_power by assumption.
    split; [intro d; exact (Nat.gauss h 2 _ d cp)|apply Nat.divide_mul_r].
Qed.

(* The bounded division count and its characterization are shared with the periods suite. *)
Fixpoint division_depth t fuel q :=
  match fuel with 0 => 0 | S k => if q mod t =? 0 then S (division_depth t k (q/t)) else 0 end.

Local Lemma power_depth_test t q (ht : 1<t) (hq : 0<q) k :
  Nat.divide (t^k) q <-> k<=division_depth t q q.
Proof.
  assert (aux : forall fuel x, 0<x -> x<=fuel -> forall j, Nat.divide (t^j) x <-> j<=division_depth t fuel x).
  { induction fuel as [|fuel ih]; intros x hx bound j; [lia|]. cbn [division_depth].
    destruct (Nat.eqb_spec (x mod t) 0) as [div|miss].
    - assert (eq : x=t*(x/t)) by (apply Nat.Div0.div_exact; exact div).
      assert (pos : 0<x/t) by nia. pose proof (Nat.div_lt x t hx ht).
      destruct j as [|j]; [split; [lia|intros; apply Nat.divide_1_l]|].
      rewrite Nat.pow_succ_r'. rewrite eq at 1.
      rewrite Nat.mul_divide_cancel_l by lia. rewrite ih by lia. lia.
    - destruct j as [|j]; [split; [lia|intros; apply Nat.divide_1_l]|]. split; [|lia].
      intro h. exfalso. apply miss, Nat.Lcm0.mod_divide.
      eapply Nat.divide_trans; [|exact h]. rewrite Nat.pow_succ_r'. apply Nat.divide_factor_l. }
  apply aux; lia.
Qed.

Definition valuation p x := division_depth p x x.

Local Lemma lte_parts p x (hp : 1<p) (hx : 0<x) :
  exists u, x=p^(valuation p x)*u /\ ~Nat.divide p u.
Proof.
  set (v:=valuation p x).
  destruct (proj2 (power_depth_test p x hp hx v) (le_n v)) as [u eq].
  exists u. split; [nia|]. intros [w ew].
  assert (d : Nat.divide (p^(S v)) x) by (exists w; rewrite Nat.pow_succ_r'; nia).
  pose proof (proj1 (power_depth_test p x hp hx (S v)) d). change (S v<=v) in H; lia.
Qed.

Local Lemma lte_value p e u (hp : 1<p) (unit : ~Nat.divide p u) :
  valuation p (p^e*u)=e.
Proof.
  set (x:=p^e*u). assert (pp : 0<p^e) by (apply Nat.neq_0_lt_0,Nat.pow_nonzero; lia).
  assert (hx : 0<x) by (destruct u; [exfalso; apply unit,Nat.divide_0_r|unfold x; nia]).
  assert (lo : Nat.divide (p^e) x) by apply Nat.divide_factor_l.
  assert (hi : ~Nat.divide (p^(S e)) x).
  { unfold x. rewrite Nat.pow_succ_r', (Nat.mul_comm p (p^e)), Nat.mul_divide_cancel_l by lia. exact unit. }
  rewrite (power_depth_test p x hp hx) in lo,hi. unfold valuation; lia.
Qed.

Local Lemma lte_val_mul p x y (prime : term_prime p) (hx : 0<x) (hy : 0<y) :
  valuation p (x*y)=valuation p x+valuation p y.
Proof.
  destruct (lte_parts p x (proj1 prime) hx) as [u [xu nu]].
  destruct (lte_parts p y (proj1 prime) hy) as [v [yv nv]].
  assert (form : x*y=p^(valuation p x+valuation p y)*(u*v)) by (rewrite Nat.pow_add_r; nia).
  rewrite form. apply lte_value; [apply prime|].
  intro d. apply nv. apply (Nat.gauss p u v d).
  destruct ((proj2 prime) _ (Nat.gcd_divide_l p u)) as [h|h]; [exact h|].
  exfalso; apply nu. rewrite <-h at 1; apply Nat.gcd_divide_r.
Qed.

Theorem fib_odd_prime_lte p m k (prime : term_prime p) (hp : 2<p) (hm : 0<m)
  (hk : 0<k) (hit : Nat.divide p (fib m)) :
  valuation p (fib (m*k))=valuation p (fib m)+valuation p k.
Proof.
  assert (local_step : forall a b, 0<a -> 0<b -> Nat.divide p (fib a) -> ~Nat.divide (p^2) b ->
    valuation p (fib (a*b))=valuation p (fib a)+valuation p b).
  { intros a b ha hb div short. set (f:=fib a). set (q:=fib (a*b)/f).
    assert (factor : fib (a*b)=f*q) by (apply Nat.Div0.div_exact,Nat.Lcm0.mod_divide,fib_dvd_of_index,Nat.divide_factor_l).
    assert (fp : 0<f) by (destruct a; [lia|apply fib_succ_pos]).
    assert (full : 0<fib (a*b)) by (destruct (a*b) eqn:e; [nia|apply fib_succ_pos]).
    assert (qp : 0<q) by nia.
    assert (cert : forall e, e<=2 -> (e<=valuation p q <-> e<=valuation p b)).
    { intros e le. unfold valuation. rewrite <-!power_depth_test by lia.
      apply (fib_quotient_square_test p a b _ prime hp ha div).
      exists (p^(2-e)). rewrite <-Nat.pow_add_r. f_equal; lia. }
    specialize (cert 1 ltac:(lia)) as one. specialize (cert 2 ltac:(lia)) as two.
    rewrite (power_depth_test p b ltac:(lia) hb) in short. fold (valuation p b) in short.
    rewrite factor,lte_val_mul by assumption. lia. }
  revert m hm hit. induction k as [k ih] using (well_founded_induction lt_wf).
  intros m hm hit. destruct (Nat.eq_dec (k mod (p^2)) 0) as [dv|miss].
  - apply Nat.Lcm0.mod_divide in dv.
    assert (div : Nat.divide p k) by (eapply Nat.divide_trans; [apply Nat.divide_factor_l|exact dv]).
    destruct div as [t eq]. assert (ht : 0<t) by nia. assert (lt : t<k) by nia.
    pose proof (local_step m p hm ltac:(lia) hit) as start.
    assert (short : ~Nat.divide (p^2) p) by (intro h; pose proof (Nat.divide_pos_le (p^2) p ltac:(lia) h) as le; clear -hp le; cbn [Nat.pow] in le; nia).
    assert (hit' : Nat.divide p (fib (m*p))) by (eapply Nat.divide_trans; [exact hit|apply fib_dvd_of_index,Nat.divide_factor_l]).
    pose proof (ih t lt ht (m*p) ltac:(nia) hit') as next.
    replace (m*k) with (m*p*t) by nia. rewrite next,(start short).
    assert (vk : valuation p k=valuation p p+valuation p t) by (rewrite eq,lte_val_mul by (try assumption; lia); lia). lia.
  - apply local_step; try assumption. intro d; apply miss,Nat.Lcm0.mod_divide,d.
Qed.

Local Lemma lte_miss p x (hp : 1<p) (miss : ~Nat.divide p x) : valuation p x=0.
Proof. replace x with (p^0*x) at 1 by (cbn [Nat.pow]; ring). apply lte_value; assumption. Qed.

Theorem fib_valuation_from_rank p r n (prime : term_prime p) (hp : 2<p)
  (first : first_zero_index p r) (hn : 0<n) :
  valuation p (fib n)=if n mod r =? 0 then valuation p (fib r)+valuation p (n/r) else 0.
Proof.
  destruct (Nat.eqb_spec (n mod r) 0) as [yes|no].
  - pose proof (Nat.Div0.div_exact n r) as form. apply form in yes.
    rewrite yes at 1. apply fib_odd_prime_lte; [exact prime|exact hp|apply first|nia|apply first].
  - apply lte_miss; [lia|]. intro hit. apply no,Nat.Lcm0.mod_divide,(fib_rank_test p r first),hit.
Qed.

Theorem lucas_valuation_from_rank p r n (prime : term_prime p) (hp : 2<p)
  (first : first_zero_index p r) (hn : 0<n) :
  valuation p (lucas n)=if andb ((2*n) mod r =? 0) (negb (n mod r =? 0))
      then valuation p (fib r)+valuation p (2*n/r) else 0.
Proof.
  pose proof (fib_valuation_from_rank p r (2*n) prime hp first ltac:(lia)) as dbl.
  assert (fp : 0<fib n) by (destruct n; [lia|apply fib_succ_pos]).
  rewrite fib_double_lucas,(lte_val_mul p _ _ prime fp (lucas_pos n)) in dbl.
  destruct (Nat.eqb_spec (n mod r) 0) as [yes|no].
  - replace (andb ((2*n) mod r =? 0) (negb true)) with false by (destruct ((2*n) mod r =? 0); reflexivity).
    apply lte_miss; [lia|]. intro hit.
    apply Nat.Lcm0.mod_divide in yes. apply (fib_rank_test p r first) in yes.
    pose proof (Nat.gcd_greatest _ _ _ yes hit) as d. rewrite fib_lucas_gcd in d.
    pose proof (Nat.divide_trans _ _ _ d (Nat.gcd_divide_r (fib n) 2)) as bad.
    pose proof (Nat.divide_pos_le p 2 ltac:(lia) bad); lia.
  - assert (miss : ~Nat.divide p (fib n)) by (intro h; apply no,Nat.Lcm0.mod_divide,(fib_rank_test p r first),h).
    rewrite (lte_miss p (fib n) ltac:(lia) miss) in dbl. destruct ((2*n) mod r =? 0); simpl in *; lia.
Qed.

Theorem six_step_mod_eight u (step : follows u) n :
  u (n+6) mod 8=(5*u n) mod 8.
Proof.
  pose proof (addition u step n 5) as eq.
  change (u (S(n+5))=5*u n+8*u (S n)) in eq.
  replace (n+6) with (S(n+5)) by lia. rewrite eq,(Nat.mul_comm 8),Nat.Div0.mod_add. reflexivity.
Qed.

Theorem dyadic_seed_residues k :
  fib (6*k+3) mod 8=2 /\ lucas (6*k+3) mod 8=4 /\ lucas (6*k) mod 8=2.
Proof.
  induction k as [|k [f [l e]]]; [repeat split; reflexivity|].
  replace (6*S k+3) with ((6*k+3)+6) by lia.
  replace (6*S k) with (6*k+6) by lia.
  rewrite (six_step_mod_eight fib fib_step),!(six_step_mod_eight lucas (fun _=>eq_refl)).
  rewrite <- (Nat.Div0.mul_mod_idemp_r 5 (fib _) 8), <- (Nat.Div0.mul_mod_idemp_r 5 (lucas (6*k+3)) 8), <- (Nat.Div0.mul_mod_idemp_r 5 (lucas (6*k)) 8),f,l,e. repeat split; reflexivity.
Qed.

Local Lemma dyadic_small_order x (hx : 0<x) :
  (x mod 8=2 -> valuation 2 x=1) /\ (x mod 8=4 -> valuation 2 x=2).
Proof.
  pose proof (power_depth_test 2 x ltac:(lia) hx 1) as one.
  pose proof (power_depth_test 2 x ltac:(lia) hx 2) as two.
  pose proof (power_depth_test 2 x ltac:(lia) hx 3) as three.
  change (Nat.divide 2 x <-> 1<=valuation 2 x) in one.
  change (Nat.divide 4 x <-> 2<=valuation 2 x) in two.
  change (Nat.divide 8 x <-> 3<=valuation 2 x) in three.
  rewrite <-Nat.Lcm0.mod_divide in one,two,three.
  pose proof (Nat.Div0.div_mod x 8). pose proof (Nat.Div0.div_mod x 4). pose proof (Nat.Div0.div_mod x 2).
  pose proof (Nat.mod_upper_bound x 4 ltac:(lia)). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia.
Qed.

Theorem lucas_two_valuation n :
  valuation 2 (lucas n)=if n mod 6 =? 0 then 1 else if n mod 3 =? 0 then 2 else 0.
Proof.
  pose proof (Nat.Div0.div_mod n 6). pose proof (Nat.mod_upper_bound n 6 ltac:(lia)). pose proof (Nat.Div0.div_mod n 3).
  pose proof (dyadic_seed_residues (n/6)) as [f [l e]].
  destruct (Nat.eqb_spec (n mod 6) 0) as [six|six].
  - apply (proj1 (dyadic_small_order _ (lucas_pos n))). replace n with (6*(n/6)) at 1 by lia. exact e.
  - destruct (Nat.eqb_spec (n mod 3) 0) as [three|three].
    + apply (proj2 (dyadic_small_order _ (lucas_pos n))). replace n with (6*(n/6)+3) at 1 by lia. exact l.
    + apply lte_miss; [lia|]. intro d. apply three,Nat.Lcm0.mod_divide,(lucas_even_iff n),d.
Qed.

Theorem fib_two_valuation n (hn : 0<n) :
  valuation 2 (fib n)=if n mod 6 =? 0 then valuation 2 n+2 else if n mod 3 =? 0 then 1 else 0.
Proof.
  induction n as [n ih] using (well_founded_induction lt_wf).
  pose proof (Nat.Div0.div_mod n 6). pose proof (Nat.mod_upper_bound n 6 ltac:(lia)). pose proof (Nat.Div0.div_mod n 3).
  pose proof (Nat.Div0.div_mod n 2). pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
  destruct (Nat.eqb_spec (n mod 6) 0) as [six|six].
  - set (t:=n/2). assert (eq : n=2*t) by (unfold t; lia).
    assert (ht : 0<t) by lia. assert (lt : t<n) by lia.
    assert (three : t mod 3=0) by (apply Nat.Lcm0.mod_divide; exists (n/6); lia).
    specialize (ih t lt ht). rewrite three,Nat.eqb_refl in ih.
    pose proof (lucas_two_valuation t) as trace. rewrite three,Nat.eqb_refl in trace.
    assert (prime : term_prime 2) by (apply prime_by_remainders; [lia|reflexivity]).
    assert (fp : 0<fib t) by (destruct t; [lia|apply fib_succ_pos]).
    rewrite eq at 1. rewrite fib_double_lucas,(lte_val_mul _ _ _ prime fp (lucas_pos t)).
    assert (scaled : valuation 2 n=1+valuation 2 t).
    { rewrite eq,lte_val_mul by (try exact prime; lia). reflexivity. }
    destruct (Nat.eqb_spec (t mod 6) 0) as [even|odd]; [lia|].
    assert (z : valuation 2 t=0) by (apply lte_miss; [lia|intros [b e]; apply odd,Nat.Lcm0.mod_divide; apply Nat.Lcm0.mod_divide in three; destruct three as [q eqt]; exists (q/2); pose proof (Nat.Div0.div_mod q 2); pose proof (Nat.mod_upper_bound q 2 ltac:(lia)); lia]). lia.
  - destruct (Nat.eqb_spec (n mod 3) 0) as [three|three].
    + assert (fp : 0<fib n) by (destruct n; [lia|apply fib_succ_pos]).
      apply (proj1 (dyadic_small_order _ fp)). replace n with (6*(n/6)+3) at 1 by lia.
      apply dyadic_seed_residues.
    + apply lte_miss; [lia|]. intro d. apply three,Nat.Lcm0.mod_divide,(fib_even_index n),d.
Qed.

Local Lemma first_from_divisibility d r (hr : 0<r)
  (test : forall n, 0<n -> (Nat.divide d (fib n) <-> Nat.divide r n)) : first_zero_index d r.
Proof.
  split; [exact hr|]. split; [apply (test r hr),Nat.divide_refl|].
  intros n hn h. apply (Nat.divide_pos_le _ _ hn), (test n hn), h.
Qed.

Theorem two_power_rank j :
  first_zero_index (2^(S j)) (if j =? 0 then 3 else 6*2^(j-2)).
Proof.
  destruct j as [|j].
  - change (first_zero_index 2 3). apply first_from_divisibility; [lia|intros; apply fib_even_index].
  - change (first_zero_index (2^(S(S j))) (6*2^(S j-2))).
    assert (powpos : 0<2^(S j-2)) by (apply Nat.neq_0_lt_0,Nat.pow_nonzero; lia).
    apply first_from_divisibility; [nia|]. intros n hn.
    assert (fp : 0<fib n) by (destruct n; [lia|apply fib_succ_pos]).
    rewrite (power_depth_test 2 (fib n) ltac:(lia) fp). fold (valuation 2 (fib n)).
    rewrite fib_two_valuation by exact hn.
    destruct (Nat.eqb_spec (n mod 6) 0) as [six|six].
    + apply Nat.Lcm0.mod_divide in six. destruct six as [k eq].
      replace n with (6*k) in * by nia. assert (hk : 0<k) by nia.
      rewrite Nat.mul_divide_cancel_l by lia.
      assert (prime : term_prime 2) by (apply prime_by_remainders; [lia|reflexivity]).
      rewrite (lte_val_mul 2 6 k prime ltac:(lia) hk), (power_depth_test 2 k ltac:(lia) hk).
      change (S(S j)<=1+valuation 2 k+2 <-> S j-2<=valuation 2 k). lia.
    + assert (miss : ~Nat.divide (6*2^(S j-2)) n) by (intro h; apply six,Nat.Lcm0.mod_divide; eapply Nat.divide_trans; [apply Nat.divide_factor_l|exact h]).
      destruct (n mod 3 =? 0); split; [lia|contradiction|lia|contradiction].
Qed.

Theorem odd_prime_power_rank p r (prime : term_prime p) (hp : 2<p)
  (first : first_zero_index p r) j :
  first_zero_index (p^S j) (r*p^(S j-valuation p (fib r))).
Proof.
  assert (hr : 0<r) by apply first.
  assert (powpos : 0<p^(S j-valuation p (fib r))) by (apply Nat.neq_0_lt_0,Nat.pow_nonzero; lia).
  apply first_from_divisibility; [nia|]. intros n hn.
  assert (fp : 0<fib n) by (destruct n; [lia|apply fib_succ_pos]).
  rewrite (power_depth_test p (fib n) ltac:(lia) fp). fold (valuation p (fib n)).
  rewrite (fib_valuation_from_rank p r n prime hp first hn).
  destruct (Nat.eqb_spec (n mod r) 0) as [hit|miss].
  - apply Nat.Lcm0.mod_divide in hit. destruct hit as [k eq].
    replace n with (r*k) in * by nia. assert (hk : 0<k) by nia.
    rewrite Nat.mul_divide_cancel_l by lia.
    replace (r*k/r) with k by (rewrite Nat.mul_comm,Nat.div_mul by lia; reflexivity).
    rewrite (power_depth_test p k ltac:(lia) hk). fold (valuation p k). lia.
  - split; [lia|]. intro d. exfalso; apply miss,Nat.Lcm0.mod_divide. eapply Nat.divide_trans; [apply Nat.divide_factor_l|exact d].
Qed.

Theorem rank_prime_factor_test d n (hn : 0<n) :
  first_zero_index d n <-> Nat.divide d (fib n) /\
    forall k q, term_prime q -> n=k*q -> ~Nat.divide d (fib k).
Proof.
  split.
  - intros [_ [hit least]]. split; [exact hit|]. intros k q [big _] eq other.
    specialize (least k ltac:(nia) other). nia.
  - intros [hit miss]. split; [exact hn|]. split; [exact hit|].
    intros m hm other. destruct (le_dec n m); [assumption|exfalso].
    set (g:=Nat.gcd n m).
    assert (small : g<n) by (pose proof (Nat.divide_pos_le _ _ hm (Nat.gcd_divide_r n m)); unfold g; lia).
    destruct (Nat.gcd_divide_l n m) as [s eq]. fold g in eq.
    destruct (term_has_prime s ltac:(nia)) as (q & pr & w & fac).
    apply (miss (g*w) q pr ltac:(nia)).
    eapply Nat.divide_trans; [apply (proj2 (fib_shared_divisor n m d)); auto|].
    apply fib_dvd_of_index, Nat.divide_factor_l.
Qed.

Theorem semiprime_rank_iff a b d (pa : term_prime a) (pb : term_prime b) :
  first_zero_index d (a*b) <-> Nat.divide d (fib (a*b)) /\ ~Nat.divide d (fib a) /\ ~Nat.divide d (fib b).
Proof.
  rewrite rank_prime_factor_test by (destruct pa,pb; nia). split.
  - intros [hit miss]. split; [exact hit|]. split; [exact (miss a b pb eq_refl)|apply (miss b a pa); nia].
  - intros [hit [ma mb]]. split; [exact hit|]. intros k q [gt prime] eq.
    assert (div : Nat.divide q (a*b)) by (exists k; nia).
    destruct (prime (Nat.gcd q a) (Nat.gcd_divide_l _ _)) as [unit|full].
    + pose proof (Nat.gauss q a b div unit) as qb.
      destruct (proj2 pb _ qb) as [one|same]; [lia|].
      assert (k=a) by nia. now subst k.
    + assert (qa : Nat.divide q a) by (rewrite <-full at 1; apply Nat.gcd_divide_r).
      destruct (proj2 pa _ qa) as [one|same]; [lia|].
      assert (k=b) by nia. now subst k.
Qed.

Theorem prime_index_divisor_rank n d (pr : term_prime n) (big : 1<d) (hit : Nat.divide d (fib n)) :
  first_zero_index d n.
Proof.
  pose proof (prime_power_rank_iff n 0 d pr) as test. rewrite Nat.pow_1_r in test.
  apply test. split; [exact hit|]. change (~Nat.divide d 1). intro h. apply Nat.divide_1_r in h. lia.
Qed.

Theorem prime_index_primitive_exists n (pr : term_prime n) (hn : 3<=n) :
  exists p, term_prime p /\ first_zero_index p n.
Proof.
  pose proof (fib_monotone 3 n hn) as big. change (2<=fib n) in big.
  destruct (term_has_prime (fib n) ltac:(lia)) as (p & pp & hit).
  exists p. split; [exact pp|apply prime_index_divisor_rank; [exact pr|apply pp|exact hit]].
Qed.

Theorem twice_prime_lucas_rank n d (pr : term_prime n) (big : 2<d) (hit : Nat.divide d (lucas n)) :
  first_zero_index d (2*n).
Proof.
  apply semiprime_rank_iff; [apply prime_by_remainders; [lia|reflexivity]|exact pr|].
  split; [rewrite fib_double_lucas; now apply Nat.divide_mul_r|]. split.
  - change (~Nat.divide d 1). intro h. apply Nat.divide_1_r in h. lia.
  - intro f. pose proof (Nat.gcd_greatest _ _ _ f hit) as g. rewrite fib_lucas_gcd in g.
    assert (small : Nat.divide d 2) by (eapply Nat.divide_trans; [exact g|apply Nat.gcd_divide_r]).
    pose proof (Nat.divide_pos_le d 2 ltac:(lia) small). lia.
Qed.

Theorem twice_prime_primitive_exists n (pr : term_prime n) (hn : 3<n) :
  exists p, term_prime p /\ Nat.divide p (lucas n) /\ first_zero_index p (2*n).
Proof.
  pose proof (lucas_size n ltac:(lia)) as [_ size].
  destruct (term_has_prime (lucas n) ltac:(lia)) as (p & pp & hit).
  exists p. split; [exact pp|]. split; [exact hit|]. apply twice_prime_lucas_rank; try assumption.
  destruct (le_dec p 2); [|lia]. assert (p=2) by (destruct pp; lia). subst p.
  apply lucas_even_iff in hit. destruct (proj2 pr 3 hit); lia.
Qed.

Theorem fib_quotient_expansion s k : exists u v,
  fib (S s*S k)=fib (S s)*(S k*fib s^k+fib (S s)*u) /\
  fib (S (S s*S k))=fib s^(S k)+fib (S s)*v.
Proof.
  induction k as [|k [u [v [h g]]]].
  - exists 0,1. rewrite Nat.mul_1_r,fib_step. cbn [Nat.pow]. split; ring.
  - set (t:=S s*S k) in *. set (a:=fib s) in *. set (f:=fib (S s)) in *.
    exists (a*u+v),(fib t+a*v+fib (S t)).
    pose proof (addition fib fib_step t s) as first.
    pose proof (addition fib fib_step t (S s)) as next. rewrite (fib_step s) in next.
    fold a f in first,next.
    replace (S s*S(S k)) with (S(t+s)) by (unfold t; ring).
    split.
    + rewrite first,h,g. cbn [Nat.pow]. ring.
    + rewrite <- Nat.add_succ_r,next,g. cbn [Nat.pow]. ring.
Qed.

Theorem fib_quotient_divisor_test m d (hm : 0<m) (base : Nat.divide d (fib m)) k :
  Nat.divide d (fib (m*k)/fib m) <-> Nat.divide d k.
Proof.
  destruct m as [|s]; [lia|]. destruct k as [|k].
  - rewrite Nat.mul_0_r. change (Nat.divide d (0/fib (S s)) <-> Nat.divide d 0).
    now rewrite Nat.Div0.div_0_l.
  - destruct (fib_quotient_expansion s k) as (u & v & eq & _).
    rewrite eq,Nat.mul_comm,Nat.div_mul by (pose proof (fib_succ_pos s); lia).
    assert (unit : Nat.gcd d (fib s)=1).
    { apply Nat.divide_1_r. rewrite <- (fib_coprime s).
      apply Nat.gcd_greatest; [apply Nat.gcd_divide_r|].
      eapply Nat.divide_trans; [apply Nat.gcd_divide_l|exact base]. }
    assert (err : Nat.divide d (fib (S s)*u)) by now apply Nat.divide_mul_l.
    replace (S k*fib s^k+fib (S s)*u) with (fib (S s)*u+fib s^k*S k) by ring.
    rewrite <- (lte_cancel_power d (fib s) unit k (S k)).
    split; [apply Nat.divide_add_cancel_r,err|intro h; apply Nat.divide_add_r; assumption].
Qed.

Theorem fib_quotient_gcd m (hm : 0<m) k :
  Nat.gcd (fib m) (fib (m*k)/fib m)=Nat.gcd (fib m) k.
Proof.
  apply Nat.divide_antisym; apply Nat.gcd_greatest; try apply Nat.gcd_divide_l.
  - apply (proj1 (fib_quotient_divisor_test m _ hm (Nat.gcd_divide_l _ _) k)),Nat.gcd_divide_r.
  - apply (proj2 (fib_quotient_divisor_test m _ hm (Nat.gcd_divide_l _ _) k)),Nat.gcd_divide_r.
Qed.

Theorem fib_block_growth m (hm : 3<=m) k : (2*k+1)*fib m<=fib (m*S k).
Proof.
  induction k as [|k ih]; [rewrite Nat.mul_1_r; lia|].
  set (t:=m*S k) in *. assert (h : m<=t) by (unfold t; nia).
  pose proof (fib_monotone m (S t) ltac:(lia)) as low.
  pose proof (fib_monotone (S(S(S t))) (m*S(S k)) ltac:(unfold t; nia)) as bound.
  rewrite (fib_step (S t)),(fib_step t) in bound. nia.
Qed.

Theorem prime_multiplier_new_divisor m q (hm : 3<=m) (pr : term_prime q) (hq : 2<q) :
  exists p, term_prime p /\ Nat.divide p (fib (m*q)/fib m) /\ ~Nat.divide p (fib m).
Proof.
  set (x:=fib (m*q)/fib m).
  assert (fac : fib (m*q)=fib m*x) by
    (apply Nat.Div0.div_exact,Nat.Lcm0.mod_divide,fib_dvd_of_index,Nat.divide_factor_l).
  pose proof (fib_block_growth m hm (q-1)) as grow.
  replace (S(q-1)) with q in grow by lia. rewrite fac in grow.
  assert (fp : 0<fib m) by (destruct m; [lia|apply fib_succ_pos]).
  assert (big : q<x) by nia.
  assert (old : forall p, term_prime p -> Nat.divide p x -> Nat.divide p (fib m) -> p=q).
  { intros p pp d base. apply (fib_quotient_divisor_test m p ltac:(lia) base q) in d.
    destruct (proj2 pr p d); [destruct pp; lia|assumption]. }
  destruct (term_has_prime x ltac:(lia)) as (p & pp & d).
  destruct (Nat.eq_dec (fib m mod p) 0) as [base|new].
  - apply Nat.Lcm0.mod_divide in base. pose proof (old p pp d base); subst p.
    destruct d as [y eq]. assert (high : 1<y) by nia.
    destruct (term_has_prime y high) as (z & zp & zy).
    assert (zx : Nat.divide z x) by (rewrite eq; now apply Nat.divide_mul_l).
    exists z. split; [assumption|]. split; [exact zx|]. intro zbase.
    pose proof (old z zp zx zbase); subst z.
    assert (sq : Nat.divide (q^2) x) by (destruct zy as [w facy]; exists w; cbn [Nat.pow]; nia).
    apply (fib_quotient_square_test q m q (q^2) pr hq ltac:(lia) base (Nat.divide_refl _)) in sq.
    pose proof (Nat.divide_pos_le (q^2) q ltac:(lia) sq).
    cbn [Nat.pow] in *. nia.
  - exists p. split; [exact pp|]. split; [exact d|]. intro b. now apply new,Nat.Lcm0.mod_divide.
Qed.

Theorem prime_power_primitive_exists q (pr : term_prime q) k (big : 3<=q^S k) :
  exists p, term_prime p /\ first_zero_index p (q^S k).
Proof.
  destruct k as [|k].
  - rewrite Nat.pow_1_r in *. now apply prime_index_primitive_exists.
  - destruct (Nat.eq_dec q 2) as [->|neq].
    + destruct (dyadic_prime_rank_exists (S k) ltac:(lia)) as (p & pp & _ & first); now exists p.
    + assert (hq : 2<q) by (destruct pr; lia).
      set (m:=q^S k). assert (hm : 3<=m) by (unfold m; rewrite Nat.pow_succ_r'; pose proof (Nat.pow_nonzero q k ltac:(lia)); nia).
      destruct (prime_multiplier_new_divisor m q hm pr hq) as (p & pp & d & miss).
      exists p. split; [exact pp|]. apply (prime_power_rank_iff q (S k) p pr).
      split; [|exact miss]. rewrite Nat.pow_succ_r',Nat.mul_comm. fold m.
      assert (fac : fib (m*q)=fib m*(fib (m*q)/fib m)) by
        (apply Nat.Div0.div_exact,Nat.Lcm0.mod_divide,fib_dvd_of_index,Nat.divide_factor_l).
      rewrite fac. now apply Nat.divide_mul_r.
Qed.

Fixpoint strip_common fuel x a :=
  match fuel with
  | 0 => x
  | S i => let g:=Nat.gcd x a in if g =? 1 then x else strip_common i (x/g) g
  end.

Fixpoint fib_sieve (ks : list nat) x :=
  match ks with
  | nil => x
  | cons k rest => fib_sieve rest (strip_common x x (fib k))
  end.

Definition prime_cuts n ks := forall k, In k ks <-> exists q, term_prime q /\ n=k*q.

Theorem strip_common_step x a d :
  (Nat.divide d (x/Nat.gcd x a) /\ Nat.gcd d (Nat.gcd x a)=1) <->
  (Nat.divide d x /\ Nat.gcd d a=1).
Proof.
  set (g:=Nat.gcd x a).
  assert (fac : x=g*(x/g)) by (apply Nat.Div0.div_exact,Nat.Lcm0.mod_divide,Nat.gcd_divide_l).
  assert (same : Nat.divide d x -> Nat.gcd d g=Nat.gcd d a).
  { intro dx. unfold g. rewrite Nat.gcd_assoc. now rewrite (proj1 (Nat.divide_gcd_iff _ _) dx). }
  split.
  - intros [h cp]. assert (dx : Nat.divide d x) by (rewrite fac at 1; now apply Nat.divide_mul_r).
    split; [exact dx|now rewrite <- (same dx)].
  - intros [dx cp]. rewrite <- (same dx) in cp. split; [|exact cp].
    apply (Nat.gauss d g (x/g)); [now rewrite <-fac|exact cp].
Qed.

Theorem strip_common_spec fuel x a d (pos : 0<x) (bound : x<=fuel) :
  Nat.divide d (strip_common fuel x a) <-> Nat.divide d x /\ Nat.gcd d a=1.
Proof.
  revert x a pos bound. induction fuel as [|i ih]; intros x a pos bound; [lia|].
  cbn [strip_common]. set (g:=Nat.gcd x a).
  destruct (Nat.eqb_spec g 1) as [one|ne].
  - split; [intro dx; split; [exact dx|]|tauto].
    apply Nat.divide_1_r. rewrite <-one. unfold g. apply Nat.gcd_greatest; [|apply Nat.gcd_divide_r].
    eapply Nat.divide_trans; [apply Nat.gcd_divide_l|exact dx].
  - assert (gp : 0<g) by (destruct g eqn:e; [unfold g in e; apply Nat.gcd_eq_0 in e; lia|lia]).
    assert (fac : x=g*(x/g)) by (apply Nat.Div0.div_exact,Nat.Lcm0.mod_divide,Nat.gcd_divide_l).
    assert (yp : 0<x/g) by nia.
    rewrite ih by (try exact yp; pose proof (Nat.div_lt x g pos ltac:(lia)); lia).
    apply strip_common_step.
Qed.

Theorem fib_sieve_divisors ks x d (pos : 0<x) :
  Nat.divide d (fib_sieve ks x) <-> Nat.divide d x /\ forall k, In k ks -> Nat.gcd d (fib k)=1.
Proof.
  revert x pos. induction ks as [|k ks ih]; intros x pos.
  - cbn. tauto.
  - cbn [fib_sieve]. set (y:=strip_common x x (fib k)).
    assert (yp : 0<y).
    { destruct (Nat.eq_dec y 0) as [eq|ne]; [|lia].
      assert (z : Nat.divide 0 y) by (rewrite eq; apply Nat.divide_refl).
      apply (strip_common_spec x x (fib k) 0 pos ltac:(lia)) in z. destruct z as [z _].
      apply Nat.divide_0_l in z; lia. }
    rewrite ih by exact yp. unfold y. rewrite strip_common_spec by lia. cbn [In].
    split.
    + intros [[dx c] rest]. split; [exact dx|]. intros j [<-|h]; auto.
    + intros [dx all]. split; [split; [exact dx|apply all; auto]|intros; apply all; auto].
Qed.

Theorem primitive_part_spec n ks (hn : 0<n) (cuts : prime_cuts n ks) d :
  Nat.divide d (fib_sieve ks (fib n)) <->
  Nat.divide d (fib n) /\ forall j, 0<j -> j<n -> Nat.gcd d (fib j)=1.
Proof.
  assert (fp : 0<fib n) by (destruct n; [lia|apply fib_succ_pos]).
  rewrite fib_sieve_divisors by exact fp. split.
  - intros [div clean]. split; [exact div|]. intros j hj lt.
    set (g:=Nat.gcd d (fib j)). destruct (Nat.eq_dec g 1); [assumption|].
    assert (gp : 0<g) by (destruct g eqn:e; [unfold g in e; apply Nat.gcd_eq_0 in e;
      destruct j; [lia|pose proof (fib_succ_pos j); lia]|lia]).
    destruct (term_has_prime g ltac:(lia)) as (p & pp & pg).
    assert (pd : Nat.divide p d) by (eapply Nat.divide_trans; [exact pg|apply Nat.gcd_divide_l]).
    assert (pj : Nat.divide p (fib j)) by (eapply Nat.divide_trans; [exact pg|apply Nat.gcd_divide_r]).
    assert (first : first_zero_index p n).
    { apply (proj2 (rank_prime_factor_test p n hn)). split; [exact (Nat.divide_trans p d _ pd div)|].
      intros k q pq eq hit. assert (mem : In k ks) by (apply cuts; now exists q).
      pose proof (Nat.gcd_greatest _ _ _ pd hit) as common. rewrite (clean k mem) in common.
      apply Nat.divide_1_r in common. destruct pp; lia. }
    destruct first as [_ [_ least]]. specialize (least _ hj pj). lia.
  - intros [div clean]. split; [assumption|]. intros k mem. apply cuts in mem.
    destruct mem as (q & [gt _] & eq); apply clean; nia.
Qed.

Theorem primitive_part_prime_powers n ks (hn : 0<n) (cuts : prime_cuts n ks) p (pp : term_prime p) e :
  Nat.divide (p^S e) (fib_sieve ks (fib n)) <-> Nat.divide (p^S e) (fib n) /\ first_zero_index p n.
Proof.
  assert (base : Nat.divide p (p^S e)) by (rewrite Nat.pow_succ_r'; apply Nat.divide_factor_l).
  rewrite primitive_part_spec by assumption. split.
  - intros [full clean]. split; [exact full|]. split; [exact hn|]. split.
    + eapply Nat.divide_trans; eauto.
    + intros j hj pj. destruct (le_dec n j); [assumption|].
      pose proof (Nat.gcd_greatest _ _ _ base pj) as common. rewrite (clean j hj ltac:(lia)) in common.
      apply Nat.divide_1_r in common. destruct pp; lia.
  - intros [full [_ [_ least]]]. split; [exact full|]. intros j hj lt.
    assert (cp : Nat.gcd (fib j) p=1).
    { destruct (proj2 pp _ (Nat.gcd_divide_r (fib j) p)) as [one|eq]; [exact one|].
      pose proof (Nat.gcd_divide_l (fib j) p) as hit. rewrite eq in hit. specialize (least _ hj hit). lia. }
    set (g:=Nat.gcd (p^S e) (fib j)).
    assert (cg : Nat.gcd g p=1).
    { apply Nat.divide_1_r. rewrite <-cp. apply Nat.gcd_greatest; [eapply Nat.divide_trans; [apply Nat.gcd_divide_l|apply Nat.gcd_divide_r]|apply Nat.gcd_divide_r]. }
    apply Nat.divide_1_r, (proj1 (lte_cancel_power g p cg (S e) 1)).
    rewrite Nat.mul_1_r. apply Nat.gcd_divide_l.
Qed.

Theorem primitive_part_unit_iff n ks (hn : 0<n) (cuts : prime_cuts n ks) :
  fib_sieve ks (fib n)=1 <-> ~(exists p, term_prime p /\ first_zero_index p n).
Proof.
  set (r:=fib_sieve ks (fib n)).
  assert (test : forall p, term_prime p -> (Nat.divide p r <-> first_zero_index p n)).
  { intros p pp. pose proof (primitive_part_prime_powers n ks hn cuts p pp 0) as t.
    rewrite Nat.pow_1_r in t. fold r in t. split; [intro h; now apply t in h|intro h; apply t; split; [apply h|exact h]]. }
  split.
  - intros eq (p & pp & first). apply (test p pp) in first. rewrite eq in first.
    apply Nat.divide_1_r in first. destruct pp; lia.
  - intro no. destruct (Nat.eq_dec r 1); [assumption|].
    assert (fp : 0<fib n) by (destruct n; [lia|apply fib_succ_pos]).
    assert (rp : 0<r).
    { destruct (Nat.eq_dec r 0) as [eq|ne]; [|lia].
      assert (z : Nat.divide 0 r) by (rewrite eq; apply Nat.divide_refl).
      apply (fib_sieve_divisors ks (fib n) 0 fp) in z; destruct z as [z _].
      apply Nat.divide_0_l in z; lia. }
    destruct (term_has_prime r ltac:(lia)) as (p & pp & hit).
    exfalso. apply no. exists p; split; [assumption|now apply test].
Qed.

Definition proper_fib_cuts n :=
  filter (fun k => n mod k =? 0) (List.seq 1 (n-1)).
Definition primitive_part n := fib_sieve (proper_fib_cuts n) (fib n).

Local Lemma proper_fib_cuts_mem n k :
  In k (proper_fib_cuts n) <-> 0<k /\ k<n /\ Nat.divide k n.
Proof.
  unfold proper_fib_cuts. rewrite filter_In, in_seq, Nat.eqb_eq.
  destruct (Nat.eq_dec k 0); [subst; intuition lia|]. destruct n; [intuition lia|].
  rewrite Nat.Lcm0.mod_divide by assumption. intuition lia.
Qed.

Theorem divisor_index_gcd d n (hit : Nat.divide d (fib n)) j :
  Nat.gcd d (fib (Nat.gcd n j)) = Nat.gcd d (fib j).
Proof.
  rewrite <- fib_gcd, Nat.gcd_assoc. assert (g : Nat.gcd d (fib n)=d).
  { apply Nat.divide_antisym; [apply Nat.gcd_divide_l|apply Nat.gcd_greatest; [apply Nat.divide_refl|assumption]]. } now rewrite g.
Qed.

Theorem proper_divisor_sieve_spec n (hn : 0<n) d :
  Nat.divide d (primitive_part n) <->
  Nat.divide d (fib n) /\ forall j, 0<j -> j<n -> Nat.gcd d (fib j)=1.
Proof.
  assert (fp : 0<fib n) by (destruct n; [lia|apply fib_succ_pos]).
  unfold primitive_part. rewrite fib_sieve_divisors by exact fp. split.
  - intros [hit clean]. split; [exact hit|]. intros j hj lt.
    rewrite <- (divisor_index_gcd d n hit j). apply clean, proper_fib_cuts_mem.
    pose proof (Nat.divide_pos_le _ _ hj (Nat.gcd_divide_r n j)).
    assert (gp : 0<Nat.gcd n j) by (destruct (Nat.gcd n j) eqn:g; [apply Nat.gcd_eq_0 in g|]; lia).
    split; [exact gp|]. split; [lia|apply Nat.gcd_divide_l].
  - intros [hit clean]. split; [exact hit|]. intros k mem. apply proper_fib_cuts_mem in mem.
    apply clean; lia.
Qed.

Theorem proper_divisor_sieve_prime n p (hn : 0<n) (pp : term_prime p) :
  Nat.divide p (primitive_part n) <-> first_zero_index p n.
Proof.
  rewrite proper_divisor_sieve_spec by exact hn. destruct pp as [big prime]. split.
  - intros [hit clean]. split; [exact hn|]. split; [exact hit|]. intros j hj other.
    destruct (le_dec n j); [assumption|]. pose proof (clean j hj ltac:(lia)) as eq.
    pose proof (Nat.gcd_greatest _ _ _ (Nat.divide_refl p) other) as impossible.
    rewrite eq in impossible; apply Nat.divide_1_r in impossible; lia.
  - intros [_ [hit least]]. split; [exact hit|]. intros j hj lt.
    destruct (prime _ (Nat.gcd_divide_l p (fib j))) as [one|same]; [assumption|].
    pose proof (Nat.gcd_divide_r p (fib j)) as other. rewrite same in other.
    specialize (least j hj other); lia.
Qed.

Theorem proper_divisor_sieve_detects n (hn : 0<n) :
  primitive_part n <> 1 <-> exists p, term_prime p /\ first_zero_index p n.
Proof.
  split.
  - intro ne. assert (pos : 0<primitive_part n).
    { destruct (Nat.eq_dec (primitive_part n) 0) as [z|nz]; [|lia].
      assert (hit : Nat.divide 0 (primitive_part n)) by (rewrite z; apply Nat.divide_refl).
      apply proper_divisor_sieve_spec in hit; [|exact hn]. destruct hit as [hit _].
      apply Nat.divide_0_l in hit. destruct n; [lia|pose proof (fib_succ_pos n); lia]. }
    destruct (term_has_prime (primitive_part n) ltac:(lia)) as (p & pp & hit). exists p. split; [assumption|].
    now apply (proper_divisor_sieve_prime n p hn pp).
  - intros (p & pp & first) eq. apply (proper_divisor_sieve_prime n p hn pp) in first.
    rewrite eq in first; apply Nat.divide_1_r in first. destruct pp; lia.
Qed.

From Stdlib Require Import NArith Bool.

(* Binary Fibonacci pairs keep the finite certificate small enough for kernel reduction. *)
Local Fixpoint range_pair n : N*N :=
  match n with 0 => (0%N,1%N)
  | S j => let (a,b):=range_pair j in (b,(a+b)%N) end.

Local Lemma range_pair_sound n :
  N.to_nat (fst (range_pair n))=fib n /\ N.to_nat (snd (range_pair n))=fib (S n).
Proof.
  induction n as [|n ih]; [split; reflexivity|].
  cbn [range_pair]. destruct (range_pair n) as [a b]. cbn [fst snd] in *.
  rewrite N2Nat.inj_add. destruct ih as [aok bok]. rewrite aok,bok. split; reflexivity.
Qed.

Local Lemma binary_divisor a b : (a|b)%N <-> Nat.divide (N.to_nat a) (N.to_nat b).
Proof.
  split; intros [k eq].
  - exists (N.to_nat k). now rewrite eq,N2Nat.inj_mul.
  - exists (N.of_nat k). apply N2Nat.inj. now rewrite N2Nat.inj_mul,Nat2N.id.
Qed.

Local Lemma binary_gcd a b :
  N.to_nat (N.gcd a b)=Nat.gcd (N.to_nat a) (N.to_nat b).
Proof.
  apply Nat.divide_antisym.
  - apply Nat.gcd_greatest; apply binary_divisor; [apply N.gcd_divide_l|apply N.gcd_divide_r].
  - rewrite <- (Nat2N.id (Nat.gcd _ _)). apply binary_divisor,N.gcd_greatest;
    apply binary_divisor; rewrite Nat2N.id; [apply Nat.gcd_divide_l|apply Nat.gcd_divide_r].
Qed.

Local Fixpoint range_strip fuel (x a:N) :=
  match fuel with 0 => x | S i =>
    let g:=N.gcd x a in if (g =? 1)%N then x else range_strip i (x/g)%N g end.

Local Definition range_fib n := fst (range_pair n).
Local Definition range_check n :=
  let ks:=proper_fib_cuts n in
  let f:=range_fib n in
  let w:=fold_left (fun x k => range_strip n x (range_fib k)) ks f in
  (1 <? w)%N && (f mod w =? 0)%N &&
    forallb (fun k => (N.gcd w (range_fib k) =? 1)%N) ks.

Local Lemma range_check_sound n (hn : 0<n) (pass : range_check n=true) :
  exists p, term_prime p /\ first_zero_index p n.
Proof.
  unfold range_check in pass.
  remember (fold_left _ _ _) as w in pass.
  rewrite !Bool.andb_true_iff, forallb_forall in pass. destruct pass as [[big hit] clean].
  apply N.ltb_lt in big. apply N.eqb_eq in hit.
  apply N.Lcm0.mod_divide in hit. apply binary_divisor in hit.
  assert (wbig : 1<N.to_nat w) by lia.
  unfold range_fib in hit; rewrite (proj1 (range_pair_sound n)) in hit.
  assert (fp : 0<fib n) by (destruct n; [lia|apply fib_succ_pos]).
  assert (keep : Nat.divide (N.to_nat w) (primitive_part n)).
  { unfold primitive_part. apply fib_sieve_divisors; [exact fp|]. split; [assumption|].
    intros k mem. specialize (clean k mem). apply N.eqb_eq in clean.
    apply (f_equal N.to_nat) in clean. unfold range_fib in clean.
    rewrite binary_gcd,(proj1 (range_pair_sound k)) in clean. exact clean. }
  apply proper_divisor_sieve_detects; [exact hn|]. intro eq.
  rewrite eq in keep. apply Nat.divide_1_r in keep; lia.
Qed.

Theorem primitive_divisors_through_256 n (hn : 0<n) (bound : n<=256) :
  (exists p, term_prime p /\ first_zero_index p n) <-> n<>1 /\ n<>2 /\ n<>6 /\ n<>12.
Proof.
  assert (small : forall k, In k (1::2::6::12::nil) -> primitive_part k=1).
  { intros k [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity. }
  split.
  - intros yes. apply (proper_divisor_sieve_detects n hn) in yes.
    assert (miss : ~In n (1::2::6::12::nil)) by (intro m; apply yes,small,m).
    cbn in miss; intuition.
  - intros [h1 [h2 [h6 h12]]]. apply range_check_sound; [exact hn|].
    assert (grid : filter (fun k => negb (range_check k)) (List.seq 1 256)=1::2::6::12::nil)
      by (vm_compute; reflexivity).
    destruct (range_check n) eqn:r; [reflexivity|exfalso].
    assert (mem : In n (filter (fun k => negb (range_check k)) (List.seq 1 256))).
    { apply filter_In; split; [apply in_seq; lia|now rewrite r]. }
    rewrite grid in mem; cbn in mem; intuition.
Qed.

Theorem proper_divisor_sieve_agrees n ks (hn : 0<n) (cuts : prime_cuts n ks) :
  primitive_part n = fib_sieve ks (fib n).
Proof.
  assert (same : forall d, Nat.divide d (primitive_part n) <-> Nat.divide d (fib_sieve ks (fib n))).
  { intro d. rewrite (proper_divisor_sieve_spec n hn d), (primitive_part_spec n ks hn cuts d). reflexivity. }
  apply Nat.divide_antisym; apply same,Nat.divide_refl.
Qed.

Local Lemma cut_fib_pos m (hm : 0<m) : 0<fib m.
Proof. destruct m; [lia|apply fib_succ_pos]. Qed.

Theorem old_prime_power_lift p m k e (pr : term_prime p) (hm : 0<m) (hk : 0<k)
  (hit : Nat.divide p (fib m)) (power : Nat.divide (p^e) (fib (m*k))) :
  Nat.divide (p^e) (fib m*(2*k)).
Proof.
  pose proof (proj1 pr) as hp. pose proof (cut_fib_pos m hm) as fm.
  pose proof (cut_fib_pos (m*k) ltac:(nia)) as fn.
  apply (proj1 (power_depth_test p _ hp fn e)) in power.
  change (e<=valuation p (fib (m*k))) in power.
  apply (proj2 (power_depth_test p (fib m*(2*k)) hp ltac:(nia) e)).
  change (e<=valuation p (fib m*(2*k))).
  rewrite !lte_val_mul by (assumption || nia).
  destruct (Nat.eq_dec p 2) as [->|odd].
  - change (valuation 2 2) with 1.
    assert (one : 1<=valuation 2 (fib m)) by
      (apply (proj1 (power_depth_test 2 _ ltac:(lia) fm 1)); exact hit).
    rewrite fib_two_valuation in power by nia.
    destruct (Nat.eqb_spec ((m*k) mod 6) 0); [|destruct ((m*k) mod 3 =? 0); lia].
    rewrite lte_val_mul in power by assumption.
    destruct (Nat.eq_dec (m mod 2) 0) as [even|odd].
    + rewrite fib_two_valuation in one |- * by lia.
      pose proof (Nat.Div0.div_mod m 6). pose proof (Nat.mod_upper_bound m 6 ltac:(lia)).
      pose proof (Nat.Div0.div_mod m 3). pose proof (Nat.Div0.div_mod m 2).
      destruct (Nat.eqb_spec (m mod 6) 0); [lia|].
      destruct (Nat.eqb_spec (m mod 3) 0); lia.
    + rewrite (lte_miss 2 m) in power by (lia || (intro d; apply odd, Nat.Lcm0.mod_divide, d)).
      lia.
  - rewrite fib_odd_prime_lte in power by (assumption || lia). lia.
Qed.

Local Lemma cut_prime_powers_divide x y (hx : 0<x)
  (powers : forall p e, term_prime p -> Nat.divide (p^e) x -> Nat.divide (p^e) y) :
  Nat.divide x y.
Proof.
  set (g:=Nat.gcd x y). destruct (Nat.gcd_divide_l x y) as [z eq].
  fold g in eq. destruct (Nat.eq_dec z 1) as [one|many].
  - assert (x=g) by nia. rewrite H. apply Nat.gcd_divide_r.
  - destruct (term_has_prime z ltac:(nia)) as (p & pr & div).
    pose proof (proj1 pr) as hp. assert (gp : 0<g) by nia. assert (zp : 0<z) by nia.
    set (e:=valuation p x).
    assert (xe : Nat.divide (p^e) x) by
      (apply (proj2 (power_depth_test p x hp hx e)); apply le_n).
    pose proof (Nat.gcd_greatest x y (p^e) xe (powers p e pr xe)) as ge. fold g in ge.
    apply (proj1 (power_depth_test p g hp gp e)) in ge. change (e<=valuation p g) in ge.
    assert (one : 1<=valuation p z) by
      (apply (proj1 (power_depth_test p z hp zp 1)); now rewrite Nat.pow_1_r).
    unfold e in ge. rewrite eq,lte_val_mul in ge by assumption. lia.
Qed.

Theorem primitive_cut_obstruction n d (hn : 0<n)
  (cuts : forall k q, term_prime q -> n=k*q -> Nat.divide (fib k) d)
  (absent : ~(exists p, term_prime p /\ first_zero_index p n)) : Nat.divide (fib n) (d*(2*n)).
Proof.
  apply cut_prime_powers_divide; [now apply cut_fib_pos|]. intros p [|e] pr power.
  { apply Nat.divide_1_l. }
  assert (hit : Nat.divide p (fib n)) by
    (eapply Nat.divide_trans; [|exact power]; rewrite Nat.pow_succ_r'; apply Nat.divide_factor_l).
  destruct (Nat.eq_dec ((d*(2*n)) mod (p^S e)) 0) as [yes|no]; [now apply Nat.Lcm0.mod_divide|].
  exfalso. apply absent. exists p. split; [assumption|apply (proj2 (rank_prime_factor_test p n hn))].
  split; [exact hit|]. intros k q prime eq old. apply no,Nat.Lcm0.mod_divide.
  rewrite eq in power. eapply Nat.divide_trans; [apply (old_prime_power_lift p k q (S e)); (assumption || nia || exact (Nat.lt_trans _ _ _ Nat.lt_0_1 (proj1 prime)))|].
  destruct (cuts k q prime eq) as [c ec]. exists (c*k). nia.
Qed.

Theorem primitive_cut_growth n d (hn : 0<n) (hd : 0<d)
  (cuts : forall k q, term_prime q -> n=k*q -> Nat.divide (fib k) d)
  (growth : d*(2*n)<fib n) : exists p, term_prime p /\ first_zero_index p n.
Proof.
  apply (proj1 (proper_divisor_sieve_detects n hn)). intro one.
  assert (absent : ~(exists p, term_prime p /\ first_zero_index p n))
    by (intro ex; exact (proj2 (proper_divisor_sieve_detects n hn) ex one)).
  apply (primitive_cut_obstruction n d hn cuts) in absent.
  pose proof (Nat.divide_pos_le (fib n) (d*(2*n)) ltac:(nia) absent). lia.
Qed.

Local Lemma cut_fib_product a b : fib a*fib b<=fib (a+b).
Proof.
  destruct b as [|b]; [rewrite Nat.mul_0_r; lia|].
  rewrite Nat.add_succ_r,(addition fib fib_step).
  pose proof (fib_monotone a (S a) ltac:(lia)). nia.
Qed.

Local Lemma cut_fib_lower t (ht : 16<=t) : 12*t+12<fib t.
Proof.
  induction ht as [|t ht ih]; [vm_compute; lia|].
  destruct t as [|t]; [lia|]. rewrite fib_step.
  pose proof (fib_monotone 15 t ltac:(lia)) as lower.
  change (610<=fib t) in lower. lia.
Qed.

Theorem two_cut_size_bound n a b (large : 96<=n) (ha : 0<a) (hb : 0<b)
  (space : a+b+n/6<=n) : fib a*fib b*(2*n)<fib n.
Proof.
  pose proof (Nat.Div0.div_mod n 6). pose proof (Nat.mod_upper_bound n 6 ltac:(lia)).
  pose proof (cut_fib_lower (n/6) ltac:(lia)).
  pose proof (cut_fib_pos a ha). pose proof (cut_fib_pos b hb).
  apply Nat.lt_le_trans with (m:=fib a*fib b*fib (n/6)); [apply Nat.mul_lt_mono_pos_l; nia|].
  eapply Nat.le_trans; [apply Nat.mul_le_mono_r,cut_fib_product|].
  eapply Nat.le_trans; [apply cut_fib_product|now apply fib_monotone].
Qed.

Theorem two_prime_support_primitive n p q (hn : 12<n) (pp : term_prime p) (pq : term_prime q)
  (lt : p<q) (dp : Nat.divide p n) (dq : Nat.divide q n)
  (support : forall s, term_prime s -> Nat.divide s n -> s=p \/ s=q) :
  exists s, term_prime s /\ first_zero_index s n.
Proof.
  destruct (le_gt_dec n 256) as [small|large].
  { apply (proj2 (primitive_divisors_through_256 n ltac:(lia) small)); lia. }
  pose proof (proj1 pp) as hp. pose proof (proj1 pq) as hq.
  pose proof (Nat.divide_pos_le p n ltac:(lia) dp).
  pose proof (Nat.divide_pos_le q n ltac:(lia) dq).
  assert (a : 0<n/p) by (apply Nat.div_str_pos; lia).
  assert (b : 0<n/q) by (apply Nat.div_str_pos; lia).
  apply (primitive_cut_growth n (fib (n/p)*fib (n/q)) ltac:(lia)).
  - pose proof (cut_fib_pos _ a). pose proof (cut_fib_pos _ b). nia.
  - intros k s prime eq. destruct (support s prime ltac:(exists k; nia)) as [es|es]; subst s;
    rewrite eq,Nat.div_mul by lia; [apply Nat.divide_factor_l|apply Nat.divide_factor_r].
  - apply two_cut_size_bound; try lia.
    pose proof (Nat.div_le_compat_l n 2 p ltac:(lia)).
    pose proof (Nat.div_le_compat_l n 3 q ltac:(lia)).
    pose proof (Nat.Div0.div_mod n 2). pose proof (Nat.Div0.div_mod n 3).
    pose proof (Nat.Div0.div_mod n 6). lia.
Qed.

Theorem two_prime_power_product_primitive p q (pp : term_prime p) (pq : term_prime q)
  (lt : p<q) a b (hn : 12<p^(S a)*q^(S b)) :
  exists s, term_prime s /\ first_zero_index s (p^(S a)*q^(S b)).
Proof.
  apply (two_prime_support_primitive _ p q hn pp pq lt).
  - apply Nat.divide_mul_l. rewrite Nat.pow_succ_r'. apply Nat.divide_factor_l.
  - apply Nat.divide_mul_r. rewrite Nat.pow_succ_r'. apply Nat.divide_factor_l.
  - intros s pr div. destruct (Nat.eq_dec s p) as [sp|sp]; [tauto|].
    destruct (Nat.eq_dec s q) as [sq|sq]; [tauto|].
    assert (cop : forall t, term_prime t -> s<>t -> Nat.gcd s t=1).
    { intros t prime ne. destruct ((proj2 pr) _ (Nat.gcd_divide_l s t)) as [one|eq]; [exact one|].
      pose proof (Nat.gcd_divide_r s t) as d. rewrite eq in d.
      destruct ((proj2 prime) _ d); [destruct pr; lia|contradiction]. }
    apply (proj1 (lte_cancel_power s p (cop _ pp sp) (S a) _)) in div.
    replace (q^S b) with (q^S b*1) in div by lia.
    apply (proj1 (lte_cancel_power s q (cop _ pq sq) (S b) 1)) in div.
    apply Nat.divide_1_r in div. destruct pr; lia.
Qed.

Theorem primitive_quotient_certificate n d q (hn : 0<n) (hd : 0<d)
  (cuts : forall k s, term_prime s -> n=k*s -> Nat.divide (fib k) d)
  (factor : fib n=d*q) (test : ~Nat.divide q (2*n)) : exists p, term_prime p /\ first_zero_index p n.
Proof.
  apply (proj1 (proper_divisor_sieve_detects n hn)). intro one. apply test.
  assert (absent : ~(exists p, term_prime p /\ first_zero_index p n))
    by (intro ex; exact (proj2 (proper_divisor_sieve_detects n hn) ex one)).
  pose proof (primitive_cut_obstruction n d hn cuts absent) as bound.
  rewrite factor, Nat.mul_divide_cancel_l in bound by lia. exact bound.
Qed.

Fixpoint prefix_lcm (u : nat -> nat) (t : nat) :=
  match t with 0 => 1 | S j => Nat.lcm (prefix_lcm u j) (u (S j)) end.

Definition lcm_factor (u : nat -> nat) k := u k / Nat.gcd (u k) (prefix_lcm u (k-1)).

Fixpoint divisor_factor_product (u : nat -> nat) (n t : nat) :=
  match t with 0 => 1 | S j => divisor_factor_product u n j *
      (if n mod (S j) =? 0 then lcm_factor u (S j) else 1) end.

Local Lemma prefix_lcm_pos u (pos : forall i, 0<i -> 0<u i) t : 0<prefix_lcm u t.
Proof.
  induction t; [cbn; lia|]. cbn [prefix_lcm]. pose proof (pos (S t) ltac:(lia)).
  apply Nat.neq_0_lt_0. rewrite Nat.lcm_eq_0. tauto || lia.
Qed.

Theorem prefix_lcm_multiple u i t (hi : 0<i) (leq : i<=t) : Nat.divide (u i) (prefix_lcm u t).
Proof.
  induction t; [lia|]. cbn [prefix_lcm]. destruct (Nat.eq_dec i (S t)) as [->|lt].
  - apply Nat.divide_lcm_r.
  - eapply Nat.divide_trans; [apply IHt; lia|apply Nat.divide_lcm_l].
Qed.

Local Lemma lcm_val_gcd p a b (pr : term_prime p) (ha : 0<a) (hb : 0<b) :
  valuation p (Nat.gcd a b) = Nat.min (valuation p a) (valuation p b).
Proof.
  pose proof (proj1 pr) as hp.
  assert (hg : 0<Nat.gcd a b) by (apply Nat.neq_0_lt_0; rewrite Nat.gcd_eq_0; lia).
  assert (spec : forall e, e<=valuation p (Nat.gcd a b) <-> e<=valuation p a /\ e<=valuation p b).
  { intro e. unfold valuation. rewrite <- !power_depth_test by assumption. split.
    - intro d. split; eapply Nat.divide_trans; [exact d|apply Nat.gcd_divide_l|exact d|apply Nat.gcd_divide_r].
    - intros [da db]; now apply Nat.gcd_greatest. }
  pose proof (proj1 (spec _) (Nat.le_refl _)).
  pose proof (proj2 (spec (Nat.min (valuation p a) (valuation p b))) (conj (Nat.le_min_l _ _) (Nat.le_min_r _ _))). lia.
Qed.

Local Lemma lcm_val_lcm p a b (pr : term_prime p) (ha : 0<a) (hb : 0<b) :
  valuation p (Nat.lcm a b) = Nat.max (valuation p a) (valuation p b).
Proof.
  set (g:=Nat.gcd a b). assert (hg : 0<g) by (unfold g; apply Nat.neq_0_lt_0; rewrite Nat.gcd_eq_0; lia).
  assert (hl : 0<Nat.lcm a b) by (apply Nat.neq_0_lt_0; rewrite Nat.lcm_eq_0; lia).
  assert (eq : Nat.lcm a b*g=a*b).
  { unfold Nat.lcm. fold g. pose proof (Nat.Div0.div_exact b g) as spec.
    assert (bg : Nat.divide g b) by apply Nat.gcd_divide_r.
    apply Nat.Lcm0.mod_divide in bg. apply spec in bg. nia. }
  apply (f_equal (valuation p)) in eq. rewrite !lte_val_mul in eq by assumption.
  unfold g in eq. rewrite lcm_val_gcd in eq by assumption. lia.
Qed.

Local Lemma prefix_gcd_lcm a b c (ha : 0<a) (hb : 0<b) (hc : 0<c) :
  Nat.gcd a (Nat.lcm b c)=Nat.lcm (Nat.gcd a b) (Nat.gcd a c).
Proof.
  assert (gp : forall x y, 0<x -> 0<y -> 0<Nat.gcd x y) by
    (intros; apply Nat.neq_0_lt_0; rewrite Nat.gcd_eq_0; lia).
  assert (lp : forall x y, 0<x -> 0<y -> 0<Nat.lcm x y) by
    (intros; apply Nat.neq_0_lt_0; rewrite Nat.lcm_eq_0; lia).
  assert (vals : forall p, term_prime p -> valuation p (Nat.gcd a (Nat.lcm b c)) =
           valuation p (Nat.lcm (Nat.gcd a b) (Nat.gcd a c))).
  { intros p pr. rewrite lcm_val_gcd, !lcm_val_lcm, !lcm_val_gcd by auto. lia. }
  assert (bound : forall x y, 0<x -> 0<y ->
      (forall p, term_prime p -> valuation p x=valuation p y) -> Nat.divide x y).
  { intros x y hx hy same. apply cut_prime_powers_divide; [exact hx|].
    intros p e pr div. pose proof (proj1 pr) as hp.
    apply (proj2 (power_depth_test p y hp hy e)). apply (proj1 (power_depth_test p x hp hx e)) in div.
    change (e<=valuation p y). now rewrite <- (same p pr). }
  apply Nat.divide_antisym; apply bound; auto. intros p pr; symmetry; now apply vals.
Qed.

Theorem lcm_factor_step u t : prefix_lcm u (S t)=prefix_lcm u t*lcm_factor u (S t).
Proof. cbn [prefix_lcm]. unfold lcm_factor, Nat.lcm. replace (S t-1) with t by lia. now rewrite Nat.gcd_comm. Qed.

Theorem strong_divisibility_factor_step (u : nat -> nat) (pos : forall i, 0<i -> 0<u i)
  (strong : forall i j, 0<i -> 0<j -> Nat.gcd (u i) (u j)=u (Nat.gcd i j)) n (hn : 0<n) t :
  Nat.gcd (u n) (prefix_lcm u (S t)) = Nat.gcd (u n) (prefix_lcm u t) *
      (if n mod (S t) =? 0 then lcm_factor u (S t) else 1).
Proof.
  assert (ht : 0<S t) by lia. cbn [prefix_lcm]. rewrite prefix_gcd_lcm by auto using prefix_lcm_pos.
  destruct (Nat.eqb_spec (n mod (S t)) 0) as [hit|miss].
  - apply Nat.Lcm0.mod_divide in hit. assert (eq : Nat.gcd (u n) (u (S t))=u (S t))
      by (rewrite strong, Nat.gcd_comm by lia; now rewrite (proj1 (Nat.divide_gcd_iff _ _) hit)).
    rewrite eq. unfold Nat.lcm, lcm_factor. replace (S t-1) with t by lia.
    rewrite (Nat.gcd_comm (Nat.gcd _ _)),Nat.gcd_assoc,(Nat.gcd_comm (u (S t))),eq. reflexivity.
  - set (g:=Nat.gcd n (S t)). assert (hg : 0<g) by (unfold g; apply Nat.neq_0_lt_0; rewrite Nat.gcd_eq_0; lia).
    pose proof (Nat.gcd_divide_r n (S t)) as step. fold g in step.
    assert (leq : g<=t).
    { pose proof (Nat.divide_pos_le g (S t) ht step). destruct (Nat.eq_dec g (S t)); [|lia].
      exfalso. apply miss, Nat.Lcm0.mod_divide. rewrite <- e. apply Nat.gcd_divide_l. }
    pose proof (prefix_lcm_multiple u g t hg leq) as earlier. unfold g in earlier.
    rewrite <-strong in earlier by lia. rewrite Nat.mul_1_r.
    apply Nat.divide_antisym; [apply Nat.lcm_least; [apply Nat.divide_refl|apply Nat.gcd_greatest; [apply Nat.gcd_divide_l|exact earlier]]|apply Nat.divide_lcm_l].
Qed.

Theorem strong_divisibility_prefix_product (u : nat -> nat) (pos : forall i, 0<i -> 0<u i)
  (strong : forall i j, 0<i -> 0<j -> Nat.gcd (u i) (u j)=u (Nat.gcd i j)) n (hn : 0<n) t :
  Nat.gcd (u n) (prefix_lcm u t)=divisor_factor_product u n t.
Proof.
  induction t; [cbn [prefix_lcm divisor_factor_product]; apply Nat.divide_1_r, Nat.gcd_divide_r|].
  rewrite strong_divisibility_factor_step by assumption. now rewrite IHt.
Qed.

Theorem strong_divisibility_factorization (u : nat -> nat) (pos : forall i, 0<i -> 0<u i)
  (strong : forall i j, 0<i -> 0<j -> Nat.gcd (u i) (u j)=u (Nat.gcd i j)) n (hn : 0<n) :
  u n = divisor_factor_product u n n.
Proof.
  rewrite <-strong_divisibility_prefix_product by assumption. symmetry. apply Nat.divide_gcd_iff.
  apply prefix_lcm_multiple; lia.
Qed.

Theorem fib_lcm_factorization n (hn : 0<n) : fib n=divisor_factor_product fib n n.
Proof. apply strong_divisibility_factorization; auto using cut_fib_pos,fib_gcd. Qed.

Theorem fib_cofactor_lcm_spec n (hn : 0<n) d :
  Nat.divide (Nat.gcd (fib n) (prefix_lcm fib (n-1))) d <->
  forall k q, term_prime q -> n=k*q -> Nat.divide (fib k) d.
Proof.
  split.
  - intros bound k q pr eq. pose proof (proj1 pr). assert (hk : 0<k) by nia.
    eapply Nat.divide_trans; [|exact bound]. apply Nat.gcd_greatest.
    + apply fib_dvd_of_index. exists q; nia.
    + apply prefix_lcm_multiple; nia.
  - intros cuts. assert (upto : forall t, t<n -> Nat.divide (Nat.gcd (fib n) (prefix_lcm fib t)) d).
    { induction t as [|t ih]; intro lt.
      - cbn [prefix_lcm]. eapply Nat.divide_trans; [apply Nat.gcd_divide_r|apply Nat.divide_1_l].
      - change (Nat.divide (Nat.gcd (fib n) (Nat.lcm (prefix_lcm fib t) (fib (S t)))) d).
        rewrite (prefix_gcd_lcm _ _ _ (cut_fib_pos n hn) (prefix_lcm_pos fib cut_fib_pos t) (cut_fib_pos (S t) ltac:(lia))).
        apply Nat.lcm_least; [apply ih; lia|].
        set (g:=Nat.gcd (fib n) (fib (S t))).
        destruct (Nat.eq_dec (d mod g) 0) as [yes|no]; [now apply Nat.Lcm0.mod_divide|].
        assert (first : first_zero_index g n).
        { apply (proj2 (rank_prime_factor_test g n hn)). split; [apply Nat.gcd_divide_l|].
          intros k q pr eq hit. apply no,Nat.Lcm0.mod_divide.
          exact (Nat.divide_trans _ _ _ hit (cuts k q pr eq)). }
        destruct first as [_ [_ least]]. pose proof (least (S t) ltac:(lia) (Nat.gcd_divide_r _ _)). lia. }
    apply upto; lia.
Qed.

Theorem fib_lcm_factor_certificate n (hn : 0<n) (test : ~Nat.divide (lcm_factor fib n) (2*n)) :
  exists p, term_prime p /\ first_zero_index p n.
Proof.
  set (d:=Nat.gcd (fib n) (prefix_lcm fib (n-1))).
  assert (hd : 0<d) by (unfold d; apply Nat.neq_0_lt_0; rewrite Nat.gcd_eq_0; pose proof (cut_fib_pos n hn); lia).
  apply (primitive_quotient_certificate n d (lcm_factor fib n) hn hd); [| |exact test].
  - apply (proj1 (fib_cofactor_lcm_spec n hn d)), Nat.divide_refl.
  - unfold lcm_factor; fold d. apply Nat.Div0.div_exact,Nat.Lcm0.mod_divide,Nat.gcd_divide_l.
Qed.

Definition first_lucas_index p n :=
  0<n /\ Nat.divide p (lucas n) /\ forall k, k<n -> ~Nat.divide p (lucas k).

Definition first_positive_lucas_index p n :=
  0<n /\ Nat.divide p (lucas n) /\ forall k, 0<k -> k<n -> ~Nat.divide p (lucas k).

Local Lemma lucas_cancel_prime p a b (pp : term_prime p) (no : ~Nat.divide p a)
  (hit : Nat.divide p (a*b)) : Nat.divide p b.
Proof.
  apply (Nat.gauss p a b hit).
  destruct (proj2 pp _ (Nat.gcd_divide_l p a)) as [unit|eq]; [assumption|].
  exfalso. apply no. rewrite <-eq at 1. apply Nat.gcd_divide_r.
Qed.

Theorem lucas_hit_from_rank p r (pp : term_prime p) (odd : ~Nat.divide p 2)
  (first : first_zero_index p r) m :
  Nat.divide p (lucas m) <-> Nat.divide r (2*m) /\ ~Nat.divide r m.
Proof.
  rewrite <- (fib_rank_test p r first (2*m)), <- (fib_rank_test p r first m), fib_double_lucas.
  split; [intro h; split; [now apply Nat.divide_mul_r|intro f]|].
  - apply odd. eapply Nat.divide_trans; [|apply (Nat.gcd_divide_r (fib m) 2)].
    rewrite <-fib_lucas_gcd. now apply Nat.gcd_greatest.
  - intros [prod no]. exact (lucas_cancel_prime p _ _ pp no prod).
Qed.

Theorem lucas_primitive_rank p n (pp : term_prime p) (hn : 0<n) :
  first_lucas_index p n <-> first_zero_index p (2*n).
Proof.
  split.
  - intros [_ [hit early]]. assert (odd : ~Nat.divide p 2) by exact (early 0 hn).
    assert (scan : forall m, (exists r, first_zero_index p r) \/
      forall k, 0<k -> k<=m -> ~Nat.divide p (fib k)).
    { induction m as [|m [found|none]]; [right; intros; lia|now left|].
      destruct (Nat.eq_dec (fib (S m) mod p) 0) as [yes|no].
      - left. exists (S m). split; [lia|]. split; [now apply Nat.Lcm0.mod_divide|].
        intros k pos h. destruct (le_dec k m); [exfalso; exact (none k pos l h)|lia].
      - right. intros k pos le h. destruct (Nat.eq_dec k (S m)) as [->|lt].
        + apply no. now apply Nat.Lcm0.mod_divide.
        + exact (none k pos ltac:(lia) h). }
    destruct (scan (2*n)) as [[r first]|none]; [|exfalso; apply (none (2*n) ltac:(lia) ltac:(lia)); rewrite fib_double_lucas; now apply Nat.divide_mul_r].
    destruct (proj1 (lucas_hit_from_rank p r pp odd first n) hit) as [div miss].
    assert (even : Nat.divide 2 r).
    { destruct (Nat.eq_dec (r mod 2) 0) as [yes|no]; [now apply Nat.Lcm0.mod_divide|].
      exfalso. apply miss, (Nat.gauss r 2 n div).
      pose proof (Nat.gcd_divide_r r 2) as [a eq]. pose proof (Nat.gcd_divide_l r 2) as gr.
      destruct (Nat.eq_dec (Nat.gcd r 2) 2) as [two|nt]; [rewrite two in gr; apply Nat.Lcm0.mod_divide in gr; contradiction|].
      pose proof (Nat.divide_pos_le _ _ ltac:(exact (Nat.lt_0_succ 1)) (Nat.gcd_divide_r r 2)). destruct (Nat.gcd r 2) as [|[|g]]; nia. }
    destruct even as [t eq]. replace (t*2) with (2*t) in eq by lia.
    pose proof (proj1 first) as pos. assert (tn : Nat.divide t n).
    { apply (Nat.mul_divide_cancel_l t n 2 ltac:(lia)). now rewrite <-eq. }
    assert (small : ~Nat.divide r t) by (intro d; pose proof (Nat.divide_pos_le r t ltac:(lia) d); lia).
    assert (hit_t : Nat.divide p (lucas t)).
    { apply (lucas_hit_from_rank p r pp odd first). split; [rewrite <-eq;apply Nat.divide_refl|exact small]. }
    pose proof (Nat.divide_pos_le _ _ hn tn). assert (same : t=n).
    { destruct (Nat.eq_dec t n); [assumption|exfalso;exact (early t ltac:(lia) hit_t)]. }
    now rewrite <-same,<-eq.
  - intros [pos [full least]]. rewrite fib_double_lucas in full.
    assert (no : ~Nat.divide p (fib n)) by (intro d; specialize (least n hn d); lia).
    split; [lia|]. split; [exact (lucas_cancel_prime p _ _ pp no full)|].
    intros k lt h. destruct k as [|k].
    + change (Nat.divide p (fib 3)) in h.
      assert (rank : first_zero_index p (2*n)) by (split; [lia|]; split; [now rewrite fib_double_lucas|exact least]).
      apply (fib_rank_test _ _ rank) in h. destruct h as [z eq]. nia.
    + assert (f : Nat.divide p (fib (2*S k))) by (rewrite fib_double_lucas; now apply Nat.divide_mul_r).
      specialize (least (2*S k) ltac:(lia) f). lia.
Qed.

Theorem lucas_positive_primitive_rank p n (pp : term_prime p) (hn : 0<n) :
  first_positive_lucas_index p n <-> first_zero_index p (2*n) \/ (p=2 /\ n=3).
Proof.
  rewrite <-(lucas_primitive_rank p n pp hn). split.
  - intros [_ [hit early]]. destruct (Nat.eq_dec p 2) as [->|ne].
    + right. split; [reflexivity|]. apply lucas_even_iff in hit.
      pose proof (Nat.divide_pos_le _ _ hn hit).
      destruct (le_dec n 3); [lia|exfalso;apply (early 3 ltac:(lia) ltac:(lia)),lucas_even_iff,Nat.divide_refl].
    + left. split; [lia|]. split; [exact hit|]. intros [|k] lt h.
      * change (Nat.divide p 2) in h. pose proof (Nat.divide_pos_le p 2 ltac:(lia) h).
        destruct pp as [big _]. lia.
      * exact (early (S k) ltac:(lia) lt h).
  - intros [[_ [hit early]]|[-> ->]]; [split; [lia|];split; [exact hit|intros;now apply early]|].
    split; [lia|]. split; [apply lucas_even_iff,Nat.divide_refl|].
    intros k hk lt h. apply lucas_even_iff in h. pose proof (Nat.divide_pos_le _ _ hk h). lia.
Qed.

Theorem lucas_primitive_part_divides n (hn : 0<n) : Nat.divide (primitive_part (2*n)) (lucas n).
Proof.
  destruct (proj1 (proper_divisor_sieve_spec (2*n) ltac:(lia) _) (Nat.divide_refl _)) as [full clean].
  rewrite fib_double_lucas in full. exact (Nat.gauss _ _ _ full (clean n hn ltac:(lia))).
Qed.

Theorem lucas_primitive_prime_powers n ks (hn : 0<n) (cuts : prime_cuts (2*n) ks) p (pp : term_prime p) e :
  Nat.divide (p^S e) (fib_sieve ks (fib (2*n))) <-> Nat.divide (p^S e) (lucas n) /\ first_lucas_index p n.
Proof.
  rewrite lucas_primitive_rank by assumption. pose proof (primitive_part_prime_powers (2*n) ks ltac:(lia) cuts p pp e) as spec.
  split.
  - intro h. split; [|now apply spec in h as [_ h]].
    rewrite <-(proper_divisor_sieve_agrees (2*n) ks ltac:(lia) cuts) in h.
    exact (Nat.divide_trans _ _ _ h (lucas_primitive_part_divides n hn)).
  - intros [h first]. apply spec. split; [rewrite fib_double_lucas;now apply Nat.divide_mul_r|assumption].
Qed.

(* Count units directly in the positive interval [1,m]. *)
Fixpoint initial_sum (f : nat -> nat) (t : nat) : nat :=
  match t with 0 => 0 | S j => initial_sum f j + f (S j) end.

Definition unit_indicator m x := if Nat.eqb (Nat.gcd m x) 1 then 1 else 0.
Definition euler_totient m := initial_sum (unit_indicator m) m.

Local Lemma initial_sum_ext f g (eq : forall x, f x=g x) n :
  initial_sum f n=initial_sum g n.
Proof. induction n; cbn [initial_sum]; congruence. Qed.

Local Lemma unit_count_blocks m a :
  initial_sum (unit_indicator m) (a*m)=a*euler_totient m.
Proof.
  assert (shift : forall k t, initial_sum (unit_indicator m) (k*m+t)=
     initial_sum (unit_indicator m) (k*m)+initial_sum (unit_indicator m) t).
  { intros k t; induction t; [now rewrite !Nat.add_0_r|].
    rewrite Nat.add_succ_r. cbn [initial_sum]. rewrite IHt.
    replace (S (k*m+t)) with (S t+k*m) by lia.
    unfold unit_indicator. rewrite Nat.gcd_add_mult_diag_r. lia. }
  induction a; [reflexivity|]. rewrite Nat.mul_succ_l,shift,IHa. unfold euler_totient; lia.
Qed.

(* The excluded multiples in a block of length p correspond to one shorter interval. *)
Local Lemma sum_at_multiples f p (hp : 0<p) j :
  initial_sum (fun x => if Nat.eqb (x mod p) 0 then f x else 0) (j*p)=
  initial_sum (fun i => f (i*p)) j.
Proof.
  set (s:=fun x => if Nat.eqb (x mod p) 0 then f x else 0).
  assert (flat : forall t a, t<p -> initial_sum s (a*p+t)=initial_sum s (a*p)).
  { induction t; intros a lt; [now rewrite Nat.add_0_r|].
    rewrite Nat.add_succ_r. cbn [initial_sum]. rewrite IHt by lia.
    unfold s at 2. replace (S(a*p+t)) with (S t+a*p) by lia.
    rewrite Nat.Div0.mod_add. rewrite Nat.mod_small by lia. simpl. lia. }
  induction j; [reflexivity|].
  replace (S j*p) with (S(j*p+(p-1))) by nia. cbn [initial_sum].
  rewrite flat by lia. rewrite IHj. unfold s.
  replace (S(j*p+(p-1))) with (S j*p) by nia. rewrite Nat.Div0.mod_mul. reflexivity.
Qed.

Local Lemma totient_prime_unit p m (pp : term_prime p) (miss : ~Nat.divide p m) :
  Nat.gcd m p=1.
Proof.
  destruct (proj2 pp _ (Nat.gcd_divide_r m p)) as [unit|full]; [assumption|].
  exfalso. apply miss. rewrite <-full at 1. apply Nat.gcd_divide_l.
Qed.

Local Lemma totient_shared_prime p a b (hp : 1<p) (pa : Nat.divide p a) (pb : Nat.divide p b) :
  unit_indicator a b=0.
Proof.
  unfold unit_indicator. destruct (Nat.eqb_spec (Nat.gcd a b) 1) as [eq|ne]; [|reflexivity].
  pose proof (Nat.gcd_greatest _ _ _ pa pb) as d. rewrite eq in d. apply Nat.divide_1_r in d. lia.
Qed.

Theorem totient_prime_step p m (pp : term_prime p) :
  euler_totient (p*m) = (if Nat.eqb (m mod p) 0 then p else p-1)*euler_totient m.
Proof.
  set (excluded:=fun x => if Nat.eqb (x mod p) 0 then unit_indicator m x else 0).
  assert (split_sum : forall t, initial_sum (unit_indicator (p*m)) t + initial_sum excluded t =
      initial_sum (unit_indicator m) t).
  { induction t as [|t ih]; [reflexivity|]. cbn [initial_sum].
    assert (point : unit_indicator (p*m) (S t)+excluded (S t)=unit_indicator m (S t)).
    { unfold excluded. destruct (Nat.eqb_spec (S t mod p) 0) as [yes|no].
      - apply Nat.Lcm0.mod_divide in yes. rewrite (totient_shared_prime p (p*m) (S t)) by
          (first [exact (proj1 pp) | apply Nat.divide_factor_l | assumption]). lia.
      - assert (miss : ~Nat.divide p (S t)) by (intro d;apply no,Nat.Lcm0.mod_divide;exact d).
        unfold unit_indicator. rewrite (Nat.gcd_comm (p*m)),
          (gcd_cancel_factor _ _ _ (totient_prime_unit p (S t) pp miss)),Nat.gcd_comm. lia. }
    lia. }
  specialize (split_sum (p*m)). rewrite unit_count_blocks in split_sum.
  assert (projection : initial_sum excluded (p*m)=initial_sum (fun i => unit_indicator m (i*p)) m).
  { unfold excluded. rewrite Nat.mul_comm. apply sum_at_multiples. destruct pp;lia. }
  rewrite projection in split_sum.
  change (euler_totient (p*m)+initial_sum (fun i => unit_indicator m (i*p)) m=p*euler_totient m) in split_sum.
  destruct (Nat.eqb_spec (m mod p) 0) as [yes|no].
  - apply Nat.Lcm0.mod_divide in yes.
    assert (zero : forall j, initial_sum (fun i => unit_indicator m (i*p)) j=0).
    { induction j; [reflexivity|]. cbn [initial_sum]. rewrite IHj.
      apply (totient_shared_prime p); [apply pp|exact yes|apply Nat.divide_factor_r]. }
    rewrite zero in split_sum. lia.
  - assert (miss : ~Nat.divide p m) by (intro d;apply no,Nat.Lcm0.mod_divide;exact d).
    assert (eq : forall i, unit_indicator m (i*p)=unit_indicator m i).
    { intro i. unfold unit_indicator. rewrite Nat.mul_comm, gcd_cancel_factor by (now apply totient_prime_unit). reflexivity. }
    rewrite (initial_sum_ext _ _ eq m) in split_sum. fold (euler_totient m) in split_sum.
    destruct pp; nia.
Qed.

Local Definition totient_weight p w m := if Nat.eqb (m mod p) 0 then w else 1.
Local Lemma totient_weight_mono p w k m (hw : 1<=w) :
  totient_weight p w m<=totient_weight p w (k*m).
Proof.
  unfold totient_weight. destruct (Nat.eqb_spec (m mod p) 0) as [hit|miss].
  - apply Nat.Lcm0.mod_divide in hit. assert (z : (k*m) mod p=0) by (apply Nat.Lcm0.mod_divide;now apply Nat.divide_mul_r).
    rewrite z;cbn;lia.
  - destruct (Nat.eqb ((k*m) mod p) 0);lia.
Qed.

Theorem totient_cubic_bound n : n^2<=8*euler_totient n^3.
Proof.
  set (w:=fun m => totient_weight 2 4 m * totient_weight 3 2 m).
  assert (bound : forall m, m^2<=w m*euler_totient m^3).
  { intro a. induction a as [a ih] using lt_wf_ind.
    destruct (le_dec a 1) as [small|large].
    - destruct a as [|[|a]]; [vm_compute;lia|vm_compute;lia|lia].
    - destruct (term_has_prime a ltac:(lia)) as [p [pp [m eq]]].
      replace (m*p) with (p*m) in eq by lia. assert (hp : 1<p) by apply pp.
      specialize (ih m ltac:(nia)). rewrite eq,totient_prime_step by exact pp.
      pose proof (totient_weight_mono 2 4 p m ltac:(lia)) as w2.
      pose proof (totient_weight_mono 3 2 p m ltac:(lia)) as w3.
      assert (mono : w m<=w (p*m)) by (unfold w;now apply Nat.mul_le_mono).
      set (c:=if Nat.eqb (m mod p) 0 then p else p-1).
      assert (seed : p^2*w m<=c^3*w (p*m)).
      { unfold c. destruct (Nat.eqb_spec (m mod p) 0) as [old|fresh].
        - assert (ppow : p^2<=p^3) by (apply Nat.pow_le_mono_r; lia).
          now apply Nat.mul_le_mono.
        - destruct (Nat.eq_dec p 2) as [->|two].
          + assert (z : (2*m) mod 2=0) by (apply Nat.Lcm0.mod_divide,Nat.divide_factor_l).
            unfold w, totient_weight at 1 3.
            rewrite (proj2 (Nat.eqb_neq _ _) fresh),z.
            change (4*(1*totient_weight 3 2 m)<=1*(4*totient_weight 3 2 (2*m))).
            rewrite !Nat.mul_1_l. now apply Nat.mul_le_mono_l.
          + destruct (Nat.eq_dec p 3) as [->|three].
            * assert (z : (3*m) mod 3=0) by (apply Nat.Lcm0.mod_divide,Nat.divide_factor_l).
              unfold w, totient_weight at 2 4.
              rewrite (proj2 (Nat.eqb_neq _ _) fresh),z.
              change (9*(totient_weight 2 4 m*1)<=8*(totient_weight 2 4 (3*m)*2)).
              rewrite Nat.mul_1_r. replace (8*(totient_weight 2 4 (3*m)*2))
                with (16*totient_weight 2 4 (3*m)) by ring.
              apply Nat.mul_le_mono;lia.
            * assert (seed : p^2<=(p-1)^3).
              { set (z:=p-4). assert (E:p=z+4) by (unfold z;lia).
                rewrite E. replace (z+4-1) with (z+3) by lia. cbn [Nat.pow];nia. }
              now apply Nat.mul_le_mono. }
      pose proof (Nat.mul_le_mono_nonneg_l _ _ (p^2) ltac:(lia) ih) as leftbound.
      pose proof (Nat.mul_le_mono_nonneg_r _ _ (euler_totient m^3) ltac:(lia) seed) as rightbound.
      rewrite Nat.pow_mul_l. eapply Nat.le_trans; [exact leftbound|].
      rewrite Nat.mul_assoc. eapply Nat.le_trans; [exact rightbound|].
      apply Nat.eq_le_incl. rewrite Nat.pow_mul_l. ring. }
  specialize (bound n). unfold w,totient_weight in bound.
  destruct (Nat.eqb (n mod 2) 0), (Nat.eqb (n mod 3) 0); nia.
Qed.

From Stdlib Require Import ZArith.
Theorem totient_growth_cutoff n (hn : 256<n) :
  20<=euler_totient n /\ n<=euler_totient n^2.
Proof.
  set (k:=euler_totient n). pose proof (totient_cubic_bound n) as cubic. fold k in cubic.
  assert (large : 20<=k).
  { destruct (le_dec 20 k); [assumption|].
    assert (bad : 257^2<=8*19^3).
    { eapply Nat.le_trans; [apply (Nat.pow_le_mono_l 257 n 2);lia|].
      eapply Nat.le_trans; [exact cubic|]. apply Nat.mul_le_mono_l, Nat.pow_le_mono_l;lia. }
    apply Nat2Z.inj_le in bad. rewrite Nat2Z.inj_mul,!Nat2Z.inj_pow in bad.
    change (66049<=54872)%Z in bad. lia. }
  split; [assumption|]. apply (proj2 (Nat.pow_le_mono_l_iff n (k^2) 2 ltac:(lia))).
  eapply Nat.le_trans; [exact cubic|].
  replace ((k^2)^2) with (k*k^3) by (cbn [Nat.pow];ring).
  apply Nat.mul_le_mono_r. lia.
Qed.

Local Lemma totient_exp_square k (hk : 20<=k) : 6*k^2*2^k<3^k.
Proof.
  induction hk as [|k hk ih].
  - apply Nat2Z.inj_lt. rewrite !Nat2Z.inj_mul,!Nat2Z.inj_pow. vm_compute. reflexivity.
  - rewrite (Nat.pow_succ_r' 2), (Nat.pow_succ_r' 3).
    assert (step : 2*(S k)^2<=3*k^2).
    { set (j:=k-20). assert (eq:k=j+20) by (unfold j;lia).
      rewrite eq. cbn [Nat.pow];nia. }
    apply (Nat.le_lt_trans _ (3*(6*k^2*2^k))).
    + replace (6*S k^2*(2*2^k)) with ((2*(S k)^2)*(6*2^k)) by ring.
      replace (3*(6*k^2*2^k)) with ((3*k^2)*(6*2^k)) by ring.
      now apply Nat.mul_le_mono_r.
    + apply Nat.mul_lt_mono_pos_l;lia.
Qed.

Theorem totient_exponential_threshold n (hn : 256<n) :
  6*n*2^(euler_totient n)<3^(euler_totient n).
Proof.
  destruct (totient_growth_cutoff n hn) as [large upper].
  eapply Nat.le_lt_trans; [|apply totient_exp_square;exact large].
  apply Nat.mul_le_mono_r, Nat.mul_le_mono_l,upper.
Qed.

Local Open Scope bool_scope.
Local Open Scope list_scope.
(* A squarefree divisor either contains the next prime or omits it.
   Including that prime exchanges the numerator and denominator. *)
Fixpoint signed_cofactor_product (u : nat -> nat) (ps : list nat) (n : nat) : nat*nat :=
  match ps with
  | nil => (u n,1)
  | cons p rest =>
      let '(a,b) := signed_cofactor_product u rest n in
      let '(c,d) := signed_cofactor_product u rest (n/p) in (a*d,b*c)
  end.

Definition index_prime_list n := filter (fun p => (n mod p =? 0) &&
    forallb (fun d => negb (p mod d =? 0)) (List.seq 2 (p-2))) (List.seq 2 (n-1)).
Definition moebius_quotient u n :=
  let '(a,b) := signed_cofactor_product u (index_prime_list n) n in a/b.

Local Lemma index_prime_list_spec n (hn : 0<n) p :
  In p (index_prime_list n) <-> term_prime p /\ Nat.divide p n.
Proof.
  unfold index_prime_list. rewrite filter_In, in_seq, Bool.andb_true_iff, Nat.eqb_eq, Nat.Lcm0.mod_divide.
  split.
  - intros [bounds [hit test]]. split; [apply prime_by_remainders;[lia|exact test]|exact hit].
  - intros [[big prime] hit]. pose proof (Nat.divide_pos_le _ _ hn hit). repeat split; try lia; try assumption.
    apply forallb_forall. intros d inside. apply in_seq in inside. apply Bool.negb_true_iff, Nat.eqb_neq.
    intro zero. apply Nat.Lcm0.mod_divide in zero. destruct (prime d zero);lia.
Qed.

Local Definition prime_list_at ps n :=
  NoDup ps /\ Forall (fun q => term_prime q /\ Nat.divide q n) ps.

Local Lemma cofactor_lists p rest n (valid : prime_list_at (p::rest) n) (hn : 0<n) :
  term_prime p /\ 0<n/p /\ n=p*(n/p) /\ ~In p rest /\ prime_list_at rest n /\ prime_list_at rest (n/p).
Proof.
  destruct valid as [nd all]. inversion nd as [|? ? fresh nodup]; subst.
  inversion all as [|? ? [pp [m eq]] tail]; subst. assert (hp : 1<p) by apply pp.
  rewrite Nat.div_mul by lia. repeat split; try assumption; try nia.
  - apply (proj2 pp).
  - apply Forall_forall. intros q inside. rewrite Forall_forall in tail.
    destruct (tail _ inside) as [pq hit]. split; [assumption|].
    apply (Nat.gauss q p m); [now rewrite Nat.mul_comm|].
    rewrite Nat.gcd_comm. apply totient_prime_unit; [exact pq|].
    intro qp. destruct (proj2 pp q qp); [destruct pq;lia|subst;contradiction].
Qed.

Local Definition passes_primes ps v := forallb (fun q => negb (v mod q =? 0)) ps.
Local Lemma passes_fresh_prime ps p b (pp : term_prime p) (fresh : ~In p ps)
  (primes : Forall term_prime ps) : passes_primes ps (p*b)=passes_primes ps b.
Proof.
  induction primes as [|q rest qp tail ih]; [reflexivity|].
  cbn [passes_primes forallb]. fold (passes_primes rest (p*b)) (passes_primes rest b).
  rewrite ih by (intro mem;apply fresh;now right).
  assert (no : ~Nat.divide q p).
  { intro hit. destruct (proj2 pp q hit); [destruct qp;lia|subst;apply fresh;now left]. }
  assert (eq : (p*b mod q =? 0)=(b mod q =? 0)).
  { apply Bool.eq_true_iff_eq. rewrite !Nat.eqb_eq,!Nat.Lcm0.mod_divide. split.
    - intro d. apply (Nat.gauss q p b d). rewrite Nat.gcd_comm. now apply totient_prime_unit.
    - apply Nat.divide_mul_r. }
  now rewrite eq.
Qed.

Local Definition cofactor_term f ps n d :=
  if (n mod d =? 0) && passes_primes ps (n/d) then f d else 1.
Local Fixpoint cofactor_prefix f ps n t :=
  match t with 0 => 1 | S j => cofactor_prefix f ps n j * cofactor_term f ps n (S j) end.

Local Lemma cofactor_term_split f ps p m d (hd : 0<d) (pp : term_prime p)
  (primes : Forall term_prime ps) (fresh : ~In p ps) :
  cofactor_term f ps (p*m) d =
  cofactor_term f (p::ps) (p*m) d * cofactor_term f ps m d.
Proof.
  assert (hp : 1<p) by apply pp. unfold cofactor_term.
  change (passes_primes (p::ps) (p*m/d)) with
    (negb ((p*m/d) mod p =? 0) && passes_primes ps (p*m/d)).
  destruct (Nat.eqb_spec (m mod d) 0) as [hit|miss].
  - apply Nat.Lcm0.mod_divide in hit as [b ->].
    replace (p*(b*d)) with ((p*b)*d) by ring.
    rewrite Nat.Div0.mod_mul, !Nat.div_mul by lia.
    rewrite (Nat.mul_comm p b) at 2. rewrite Nat.Div0.mod_mul.
    rewrite passes_fresh_prime by assumption. simpl. lia.
  - destruct (Nat.eqb_spec ((p*m) mod d) 0) as [hit|other]; [|reflexivity].
    apply Nat.Lcm0.mod_divide in hit as [b eq].
    assert (qb : p*m/d=b) by (rewrite eq,Nat.div_mul by lia;reflexivity).
    assert (no : b mod p<>0).
    { intro zero. apply Nat.Lcm0.mod_divide in zero as [v ev]. apply miss,Nat.Lcm0.mod_divide.
      exists v. nia. }
    rewrite qb,(proj2 (Nat.eqb_neq _ _) no). cbn. now rewrite Nat.mul_1_r.
Qed.

Local Lemma cofactor_prefix_split f ps p m t (pp : term_prime p) (primes : Forall term_prime ps)
    (fresh : ~In p ps) :
  cofactor_prefix f ps (p*m) t =
  cofactor_prefix f (p::ps) (p*m) t * cofactor_prefix f ps m t.
Proof.
  induction t; [reflexivity|]. cbn [cofactor_prefix].
  rewrite IHt,(cofactor_term_split f ps p m (S t) ltac:(lia) pp primes fresh). ring.
Qed.

Local Lemma cofactor_prefix_padding f ps n (hn : 0<n) t (leq : n<=t) :
  cofactor_prefix f ps n t=cofactor_prefix f ps n n.
Proof.
  induction leq; [reflexivity|]. cbn [cofactor_prefix]. rewrite IHleq.
  assert (miss : n mod (S m)<>0) by
    (intro z;apply Nat.Lcm0.mod_divide in z;pose proof (Nat.divide_pos_le _ _ hn z);lia).
  unfold cofactor_term. rewrite (proj2 (Nat.eqb_neq _ _) miss). simpl;lia.
Qed.

Local Lemma cofactor_partial_inversion u f
  (factor : forall m, 0<m -> u m=cofactor_prefix f nil m m) ps n
  (hn : 0<n) (valid : prime_list_at ps n) :
  fst (signed_cofactor_product u ps n)=
  snd (signed_cofactor_product u ps n)*cofactor_prefix f ps n n.
Proof.
  revert n hn valid. induction ps as [|p rest ih]; intros n hn valid.
  - cbn. rewrite Nat.add_0_r. now apply factor.
  - destruct (cofactor_lists _ _ _ valid hn) as [pp [pos [eq [fresh [same smaller]]]]].
    pose proof (ih n hn same) as large. pose proof (ih (n/p) pos smaller) as small.
    destruct (signed_cofactor_product u rest n) as [a b] eqn:up.
    destruct (signed_cofactor_product u rest (n/p)) as [c d] eqn:down.
    cbn [fst snd] in large,small. cbn [signed_cofactor_product]. rewrite up,down. cbn [fst snd].
    assert (primes : Forall term_prime rest).
    { apply Forall_forall. intros q mem. destruct same as [_ all]. rewrite Forall_forall in all. now apply (all q mem). }
    pose proof (cofactor_prefix_split f rest p (n/p) n pp primes fresh) as split.
    rewrite <-eq in split. rewrite (cofactor_prefix_padding f rest (n/p) pos n) in split by (pose proof (proj1 pp);nia).
    rewrite large,small,split. ring.
Qed.

Local Lemma cofactor_complete f n (hn : 0<n) :
  cofactor_prefix f (index_prime_list n) n n=f n.
Proof.
  assert (none : forall d, 0<d -> d<n -> cofactor_term f (index_prime_list n) n d=1).
  { intros d pos lt. unfold cofactor_term. destruct (Nat.eqb_spec (n mod d) 0) as [hit|miss]; [|reflexivity].
    apply Nat.Lcm0.mod_divide in hit as [v eq]. assert (big : 1<v) by nia.
    assert (quot : n/d=v) by (rewrite eq,Nat.div_mul by lia;reflexivity).
    rewrite quot. destruct (passes_primes (index_prime_list n) v) eqn:test; [|reflexivity].
    destruct (term_has_prime v big) as [p [pp div]].
    assert (mem : In p (index_prime_list n)).
    { apply index_prime_list_spec; [exact hn|]. split; [exact pp|rewrite eq;now apply Nat.divide_mul_l]. }
    unfold passes_primes in test. apply forallb_forall with (x:=p) in test; [|exact mem].
    apply Bool.negb_true_iff,Nat.eqb_neq in test. exfalso. apply test,Nat.Lcm0.mod_divide,div. }
  assert (prefix : forall t, t<n -> cofactor_prefix f (index_prime_list n) n t=1).
  { induction t; [reflexivity|]. intro lt. cbn [cofactor_prefix]. rewrite IHt,none by lia. reflexivity. }
  assert (unit : passes_primes (index_prime_list n) 1=true).
  { apply forallb_forall. intros p mem. apply index_prime_list_spec in mem as [[big _] _]; [|exact hn].
    apply Bool.negb_true_iff,Nat.eqb_neq. rewrite Nat.mod_small by lia;lia. }
  destruct n; [lia|]. cbn [cofactor_prefix]. rewrite prefix by lia. unfold cofactor_term.
  rewrite Nat.Div0.mod_same,Nat.div_same by lia. rewrite unit. cbn. lia.
Qed.

Local Lemma signed_cofactor_pos u (pos : forall m, 0<m -> 0<u m) ps n (hn : 0<n)
  (valid : prime_list_at ps n) :
  0<fst (signed_cofactor_product u ps n) /\ 0<snd (signed_cofactor_product u ps n).
Proof.
  revert n hn valid. induction ps as [|p rest ih]; intros n hn valid; [cbn;split;auto|].
  destruct (cofactor_lists _ _ _ valid hn) as [_ [hm [_ [_ [v w]]]]].
  specialize (ih n hn v) as up. specialize (ih (n/p) hm w) as down.
  cbn [signed_cofactor_product]. destruct (signed_cofactor_product u rest n),
    (signed_cofactor_product u rest (n/p)); cbn in *;nia.
Qed.

Local Lemma cofactor_unfiltered u n t :
  cofactor_prefix (lcm_factor u) nil n t=divisor_factor_product u n t.
Proof.
  induction t; [reflexivity|]. cbn [cofactor_prefix divisor_factor_product]. rewrite IHt.
  unfold cofactor_term. cbn [passes_primes forallb]. now rewrite Bool.andb_true_r.
Qed.

Definition divisor_product f n := cofactor_prefix f nil n n.

Theorem divisor_product_moebius u f (pos : forall m, 0<m -> 0<u m)
  (factor : forall m, 0<m -> u m=divisor_product f m) n (hn : 0<n) :
  moebius_quotient u n=f n.
Proof.
  assert (valid : prime_list_at (index_prime_list n) n).
  { split; [apply NoDup_filter,seq_NoDup|]. apply Forall_forall. intros p mem. now apply index_prime_list_spec. }
  pose proof (cofactor_partial_inversion u f factor _ n hn valid) as eq.
  rewrite cofactor_complete in eq by exact hn.
  pose proof (proj2 (signed_cofactor_pos u pos _ n hn valid)) as denominator.
  unfold moebius_quotient. destruct (signed_cofactor_product u (index_prime_list n) n) as [a b].
  cbn in *. rewrite eq,Nat.mul_comm,Nat.div_mul by lia. reflexivity.
Qed.

Theorem strong_divisibility_factor_moebius (u : nat -> nat) (pos : forall i, 0<i -> 0<u i)
  (strong : forall i j, 0<i -> 0<j -> Nat.gcd (u i) (u j)=u (Nat.gcd i j)) n (hn : 0<n) :
  moebius_quotient u n=lcm_factor u n.
Proof.
  apply divisor_product_moebius; [exact pos| |exact hn].
  intros m hm. unfold divisor_product. rewrite cofactor_unfiltered.
  now apply strong_divisibility_factorization.
Qed.

Theorem fib_lcm_factor_moebius n (hn : 0<n) : moebius_quotient fib n=lcm_factor fib n.
Proof. apply strong_divisibility_factor_moebius; auto using cut_fib_pos,fib_gcd. Qed.

(* Partition a positive interval by the reduced denominators of i/n. *)
Local Lemma initial_sum_add f g t :
  initial_sum (fun i => f i+g i) t=initial_sum f t+initial_sum g t.
Proof. induction t; cbn [initial_sum];lia. Qed.

Local Lemma initial_sum_zero t : initial_sum (fun _ => 0) t=0.
Proof. induction t; cbn [initial_sum];lia. Qed.

Local Lemma initial_sum_swap (h : nat -> nat -> nat) a b :
  initial_sum (fun i => initial_sum (h i) b) a =
  initial_sum (fun j => initial_sum (fun i => h i j) a) b.
Proof.
  induction a; [cbn [initial_sum];symmetry;apply initial_sum_zero|].
  cbn [initial_sum]. rewrite initial_sum_add,IHa. reflexivity.
Qed.

Local Lemma initial_sum_point k t (hk : 0<k) :
  initial_sum (fun i => if i =? k then 1 else 0) t=(if k<=?t then 1 else 0).
Proof.
  induction t; [cbn;destruct k; [lia|reflexivity]|].
  cbn [initial_sum]. rewrite IHt.
  destruct (Nat.eqb_spec (S t) k), (Nat.leb_spec0 k t), (Nat.leb_spec0 k (S t));lia.
Qed.

Definition divisor_sum f n := initial_sum (fun d => if n mod d =? 0 then f d else 0) n.
Local Definition denominator_class n d i := if (n mod d =? 0) && (Nat.gcd n i =? n/d) then 1 else 0.

Local Lemma denominator_class_row n i (hn : 0<n) :
  initial_sum (fun d => denominator_class n d i) n=1.
Proof.
  set (g:=Nat.gcd n i). assert (gp : 0<g) by (apply Nat.neq_0_lt_0; unfold g; rewrite Nat.gcd_eq_0;lia).
  destruct (Nat.gcd_divide_l n i) as [k eq]. change (n=k*g) in eq.
  assert (kp : 0<k) by nia. assert (kn : k<=n) by nia.
  assert (point : forall d, denominator_class n d i=(if d =? k then 1 else 0)).
  { intro d. unfold denominator_class;fold g. destruct (Nat.eqb_spec d k) as [->|ne].
    - rewrite eq,Nat.mul_comm,Nat.Div0.mod_mul,Nat.div_mul by lia. now rewrite !Nat.eqb_refl.
    - destruct (Nat.eqb_spec (n mod d) 0) as [hit|miss]; [|reflexivity].
      apply Nat.Lcm0.mod_divide in hit as [v ev]. assert (dp : 0<d) by nia.
      rewrite ev,Nat.div_mul by lia. destruct (Nat.eqb_spec g v); [exfalso;nia|reflexivity]. }
  rewrite (initial_sum_ext _ _ point),initial_sum_point by lia.
  now rewrite (proj2 (Nat.leb_le _ _) kn).
Qed.

Local Lemma denominator_class_column n d (hn : 0<n) :
  initial_sum (denominator_class n d) n = (if n mod d =? 0 then euler_totient d else 0).
Proof.
  destruct (Nat.eqb_spec (n mod d) 0) as [hit|miss].
  - apply Nat.Lcm0.mod_divide in hit as [g eq]. assert (gp : 0<g) by nia. assert (dp : 0<d) by nia.
    assert (qd : n/d=g) by (rewrite eq,Nat.div_mul by lia;reflexivity).
    assert (cut : forall x, denominator_class n d x=(if x mod g =? 0 then denominator_class n d x else 0)).
    { intro x. destruct (Nat.eqb_spec (x mod g) 0) as [yes|no]; [reflexivity|].
      unfold denominator_class. rewrite qd. destruct (Nat.eqb_spec (Nat.gcd n x) g) as [e|ne].
      - exfalso. apply no,Nat.Lcm0.mod_divide. rewrite <-e. apply Nat.gcd_divide_r.
      - now rewrite Bool.andb_false_r. }
    rewrite (initial_sum_ext _ _ cut).
    pose proof (sum_at_multiples (denominator_class n d) g gp d) as eliminate.
    replace (d*g) with n in eliminate by nia. rewrite eliminate. unfold euler_totient. apply initial_sum_ext.
    intro i. unfold denominator_class,unit_indicator. rewrite qd,eq,Nat.Div0.mod_mul,(Nat.mul_comm g d),Nat.gcd_mul_mono_r.
    destruct (Nat.eqb_spec (Nat.gcd d i) 1) as [unit|ne]; [rewrite unit,Nat.mul_1_l,!Nat.eqb_refl;reflexivity|].
    assert (z : Nat.gcd d i*g<>g) by nia. rewrite (proj2 (Nat.eqb_neq _ _) z);reflexivity.
  - transitivity (initial_sum (fun _ => 0) n); [|apply initial_sum_zero].
    apply initial_sum_ext. intro i. unfold denominator_class. now rewrite (proj2 (Nat.eqb_neq _ _) miss).
Qed.

Theorem totient_divisor_sum n (hn : 0<n) : divisor_sum euler_totient n=n.
Proof.
  unfold divisor_sum. transitivity (initial_sum (fun d => initial_sum (denominator_class n d) n) n).
  - apply initial_sum_ext. intro d; symmetry;now apply denominator_class_column.
  - rewrite initial_sum_swap. transitivity (initial_sum (fun _ => 1) n).
    + apply initial_sum_ext. intro i;now apply denominator_class_row.
    + induction n; cbn [initial_sum]; [reflexivity|].
      destruct n; [reflexivity|]. rewrite IHn by lia;lia.
Qed.

Fixpoint signed_cofactor_sum (u : nat -> nat) (ps : list nat) (n : nat) : nat*nat :=
  match ps with
  | nil => (u n,0)
  | cons p rest =>
      let '(a,b) := signed_cofactor_sum u rest n in
      let '(c,d) := signed_cofactor_sum u rest (n/p) in (a+d,b+c)
  end.

Local Lemma signed_cofactor_power u ps n :
  signed_cofactor_product (fun i => 2^u i) ps n =
    (2^fst(signed_cofactor_sum u ps n), 2^snd(signed_cofactor_sum u ps n)).
Proof.
  revert n. induction ps as [|p ps ih]; intro n; [reflexivity|].
  cbn [signed_cofactor_sum signed_cofactor_product]. rewrite !ih.
  destruct (signed_cofactor_sum u ps n), (signed_cofactor_sum u ps (n/p)).
  cbn [fst snd]. now rewrite !Nat.pow_add_r.
Qed.

Local Lemma cofactor_power_sum f n t :
  cofactor_prefix (fun i => 2^f i) nil n t=2^initial_sum (fun d => if n mod d =? 0 then f d else 0) t.
Proof.
  induction t; [reflexivity|]. cbn [initial_sum cofactor_prefix]. unfold cofactor_term.
  cbn [passes_primes forallb]. rewrite Bool.andb_true_r, IHt,Nat.pow_add_r.
  destruct (n mod (S t) =? 0);reflexivity.
Qed.

Theorem divisor_sum_moebius u f (factor : forall m, 0<m -> u m=divisor_sum f m) n (hn : 0<n) :
  let '(a,b) := signed_cofactor_sum u (index_prime_list n) n in a=b+f n.
Proof.
  assert (valid : prime_list_at (index_prime_list n) n).
  { split; [apply NoDup_filter,seq_NoDup|]. apply Forall_forall. intros p mem. now apply index_prime_list_spec. }
  assert (powers : forall m, 0<m -> 2^u m=cofactor_prefix (fun i => 2^f i) nil m m).
  { intros m hm. rewrite cofactor_power_sum,(factor m hm). reflexivity. }
  pose proof (cofactor_partial_inversion _ _ powers _ n hn valid) as eq.
  rewrite signed_cofactor_power,cofactor_complete in eq by lia.
  destruct (signed_cofactor_sum u (index_prime_list n) n). cbn [fst snd] in eq.
  rewrite <-Nat.pow_add_r in eq. apply (Nat.pow_inj_r 2);lia.
Qed.

Theorem totient_moebius_sum n (hn : 0<n) :
  let '(a,b) := signed_cofactor_sum (fun i => i) (index_prime_list n) n in a=b+euler_totient n.
Proof.
  apply (divisor_sum_moebius (fun i => i) euler_totient); [intros m hm; symmetry;now apply totient_divisor_sum|exact hn].
Qed.

(* Clear all denominators so a finite product estimate needs only natural arithmetic. *)
Fixpoint prefix_product (f : nat -> nat) (t : nat) : nat :=
  match t with 0 => 1 | S i => prefix_product f i * f (S i) end.

Theorem geometric_product_floor (a b : nat -> nat) n
  (local_bound : forall k, 0<k -> k<=n -> (5^k-2^k)*b k <= 5^k*a k) :
  (5^n+2*2^n)*prefix_product b n <= 3*5^n*prefix_product a n.
Proof.
  induction n as [|n ih]; [cbn;lia|].
  specialize (ih (fun k hk ht => local_bound k hk (Nat.le_trans _ _ _ ht (Nat.le_succ_diag_r n)))).
  specialize (local_bound (S n) (Nat.lt_0_succ _) (Nat.le_refl _)).
  cbn [prefix_product]. rewrite !Nat.pow_succ_r' in local_bound |- *.
  assert (le : 2^n <= 5^n) by (apply Nat.pow_le_mono_l;lia).
  set (x:=5^n) in *. set (y:=2^n) in *.
  assert (step : 5*x*(5*x+4*y) <= 5*(x+2*y)*(5*x-2*y)).
  { destruct (Nat.le_exists_sub _ _ le) as [z [eq _]]. replace (5*x-2*y) with (3*y+5*z) by lia. rewrite eq. nia. }
  pose proof (Nat.mul_le_mono_r _ _ (prefix_product b n*b (S n)) step) as one.
  pose proof (Nat.mul_le_mono_r _ _ (5*(5*x-2*y)*b (S n)) ih) as two.
  pose proof (Nat.mul_le_mono_r _ _ (15*x*prefix_product a n) local_bound) as three.
  assert (pos : 0<5*x) by (unfold x; pose proof (Nat.pow_nonzero 5 n);nia).
  apply (proj2 (Nat.mul_le_mono_pos_l _ _ _ pos)). nia.
Qed.

(* An error interval about one controls both a factor and its reciprocal. *)
Local Lemma correction_both_directions x y a b (hx : 0<x) (order : y<=x)
  (upper : x*a<=(x+y)*b) :
  (x-y)*a<=x*b.
Proof.
  pose proof (Nat.mul_le_mono_l _ _ (x-y) upper) as bound.
  assert (sq : (x-y)*(x+y)<=x*x).
  { destruct (Nat.le_exists_sub _ _ order) as [z [eq _]]. replace (x-y) with z by lia. rewrite eq. nia. }
  pose proof (Nat.mul_le_mono_r _ _ b sq).
  apply (proj2 (Nat.mul_le_mono_pos_l _ _ _ hx)). nia.
Qed.

Theorem signed_correction_product_floor (a b : nat -> nat) (inverse : nat -> bool) n
  (error : forall k, 0<k -> k<=n ->
    (5^k-2^k)*b k<=5^k*a k /\ 5^k*a k<=(5^k+2^k)*b k) :
  (5^n+2*2^n)*prefix_product (fun k => if inverse k then a k else b k) n <=
  3*5^n*prefix_product (fun k => if inverse k then b k else a k) n.
Proof.
  apply geometric_product_floor. intros k hk kn. destruct (error k hk kn) as [lo hi].
  destruct (inverse k); [|exact lo]. apply correction_both_directions; auto.
  - apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia.
  - apply Nat.pow_le_mono_l;lia.
Qed.

(* Twice the Fibonacci-coordinate lower estimate for the even golden power. *)
Definition binet_denominator k := fib (2*k)+2*fib (S (2*k)).

Theorem binet_denominator_step k :
  2*binet_denominator (S k)=5*binet_denominator k+fib (2*k).
Proof.
  unfold binet_denominator. replace (2*S k) with (S(S(2*k))) by lia.
  rewrite (fib_step (S (2*k))), (fib_step (2*k)); lia.
Qed.

Theorem binet_denominator_growth k : 2*5^k <= 2^k*binet_denominator k.
Proof.
  induction k; [reflexivity|]. rewrite !Nat.pow_succ_r'.
  pose proof (Nat.mul_le_mono_l _ _ 5 IHk).
  pose proof (f_equal (fun x => 2^k*x) (binet_denominator_step k));cbn beta in *. nia.
Qed.

Theorem binet_correction_product_floor (a b : nat -> nat) (inverse : nat -> bool) n
  (error : forall k, 0<k -> k<=n ->
    binet_denominator k*b k <= binet_denominator k*a k+2*b k /\
    binet_denominator k*a k <= binet_denominator k*b k+2*b k) :
  (5^n+2*2^n)*prefix_product (fun k => if inverse k then a k else b k) n <=
  3*5^n*prefix_product (fun k => if inverse k then b k else a k) n.
Proof.
  apply signed_correction_product_floor. intros k hk kn.
  destruct (error k hk kn) as [lo hi]. pose proof (binet_denominator_growth k) as growth.
  assert (pos : 0<binet_denominator k) by (pose proof (Nat.pow_nonzero 5 k);nia).
  assert (le : 2^k<=5^k) by (apply Nat.pow_le_mono_l;lia).
  set (x:=5^k) in *. set (y:=2^k) in *. set (d:=binet_denominator k) in *.
  pose proof (Nat.mul_le_mono_r _ _ (b k) growth).
  pose proof (Nat.mul_le_mono_l _ _ x lo).
  pose proof (Nat.mul_le_mono_l _ _ x hi).
  split; apply (proj2 (Nat.mul_le_mono_pos_l _ _ _ pos)); [|nia].
  destruct (Nat.le_exists_sub _ _ le) as [z [eq _]]. replace (x-y) with z by lia. rewrite eq in *. nia.
Qed.

Definition binet_lower_denominator k := 2*fib (2*k)+3*fib (S (2*k)).

Local Lemma even_fib_norm k :
  fib (S(2*k))^2 = fib (2*k)*fib (S(2*k))+fib (2*k)^2+1.
Proof.
  induction k; [reflexivity|].
  replace (2*S k) with (S(S(2*k))) by lia.
  rewrite (fib_step (S (2*k))), (fib_step (2*k)). remember (fib (S(2*k))) as g in *. remember (fib (2*k)) as f in *. clear Heqg Heqf. rewrite !Nat.pow_2_r in *. nia.
Qed.

(* Residuals of X^2 - L_(2k) X + 1 at 2/B and 3/C, after clearing denominators. *)
Theorem binet_root_bracket k :
  let f:=fib (2*k) in let l:=lucas (2*k) in
  let b:=binet_denominator k in let c:=binet_lower_denominator k in
  2*l*b=b^2+4+f^2 /\ c^2+9=3*l*c+f^2 /\ 2*c=3*b+f.
Proof.
  cbn zeta. unfold binet_denominator,binet_lower_denominator.
  pose proof (even_fib_norm k).
  pose proof (lucas_trace (2*k)) as trace.
  pose proof (f_equal (fun t => t*fib (2*k)) trace).
  pose proof (f_equal (fun t => t*fib (S(2*k))) trace).
  cbn beta in *. remember (fib (S(2*k))) as g in *. remember (fib (2*k)) as f in *. remember (lucas (2*k)) as l in *. clear Heqg Heqf Heql. rewrite !Nat.pow_2_r in *. repeat split;nia.
Qed.

(* Binet factorization and the unrestricted primitive-divisor classifications. *)
From Stdlib Require Import Reals Psatz Lra.
Local Open Scope R_scope.

Definition golden_root : R := (1+sqrt 5)/2.
Definition golden_conjugate : R := (1-sqrt 5)/2.
Definition binet_error k := 1-(golden_conjugate/golden_root)^k.

Local Lemma golden_bounds : 3/2<golden_root /\ golden_root<5/3 /\ golden_conjugate<0.
Proof.
  unfold golden_root,golden_conjugate. pose proof (sqrt_pos 5).
  pose proof (sqrt_def 5 ltac:(lra));repeat split;nra.
Qed.

Local Lemma golden_equations : golden_root^2=golden_root+1 /\ golden_conjugate^2=golden_conjugate+1.
Proof. unfold golden_root,golden_conjugate. pose proof (sqrt_def 5 ltac:(lra)). split;nra. Qed.

Local Lemma binet_fib_value k : INR (fib k)*sqrt 5=golden_root^k-golden_conjugate^k.
Proof.
  assert (step : forall r : R, r^2=r+1 -> forall j, r^(S(S j))=r^j+r^(S j)).
  { intros r eq j. cbn [pow]. pose proof (f_equal (fun t : R => r^j*t) eq) as h. cbn beta in h. nra. }
  assert (pair : forall j, (fun k => INR (fib k)*sqrt 5=golden_root^k-golden_conjugate^k) j /\
                           (fun k => INR (fib k)*sqrt 5=golden_root^k-golden_conjugate^k) (S j)).
  { induction j as [|j [a b]].
    - split; [change (0*sqrt 5=1-1);ring|change (1*sqrt 5=golden_root*1-golden_conjugate*1);unfold golden_root,golden_conjugate;lra].
    - split; [exact b|]. cbn beta in *. rewrite fib_step,plus_INR.
      destruct golden_equations as [rp rq]. rewrite (step _ rp),(step _ rq). lra. }
  exact (proj1 (pair k)).
Qed.

Local Lemma fib_binet_split k : INR (fib k)=golden_root^k/sqrt 5*binet_error k.
Proof.
  destruct golden_bounds as [rp _].
  assert (np : golden_root^k<>0) by (apply pow_nonzero;lra).
  assert (ns : sqrt 5<>0) by (pose proof (sqrt_lt_R0 5 ltac:(lra));lra).
  unfold binet_error. unfold Rdiv at 2. rewrite Rpow_mult_distr,pow_inv.
  replace (golden_root^k/sqrt 5*(1-golden_conjugate^k*/golden_root^k))
    with ((golden_root^k-golden_conjugate^k)/sqrt 5) by (field;auto).
  rewrite <- binet_fib_value. field;auto.
Qed.

Definition flip_sign (x : nat*bool) := (fst x,negb (snd x)).
Fixpoint signed_indices (ps : list nat) n : list (nat*bool) :=
  match ps with
  | nil => (n,false)::nil
  | p::rest => signed_indices rest n ++ map flip_sign (signed_indices rest (n/p)%nat)
  end.

Fixpoint signed_factors (f : nat -> R) (xs : list (nat*bool)) : R :=
  match xs with
  | nil => 1
  | (k,b)::rest => (if b then /f k else f k)*signed_factors f rest
  end.

Local Lemma signed_factors_step f p ps n :
  signed_factors f (signed_indices (p::ps) n)=
  signed_factors f (signed_indices ps n)/signed_factors f (signed_indices ps (n/p)%nat).
Proof.
  assert (app : forall xs ys, signed_factors f (xs++ys)=signed_factors f xs*signed_factors f ys).
  { induction xs as [|[k b] xs ih]; intro ys;cbn; [ring|rewrite ih;ring]. }
  assert (flip : forall xs, signed_factors f (map flip_sign xs)= /signed_factors f xs).
  { induction xs as [|[k []] xs ih]; cbn [map signed_factors flip_sign fst snd negb];
      rewrite ?ih, ?Rinv_mult, ?Rinv_inv, ?Rinv_1;reflexivity. }
  cbn [signed_indices]. now rewrite app,flip.
Qed.

Local Lemma signed_factors_ext f g (point : forall i, f i=g i) xs :
  signed_factors f xs=signed_factors g xs.
Proof. induction xs as [|[k b] xs ih]; [reflexivity|cbn [signed_factors]; now rewrite point,ih]. Qed.

Local Lemma signed_factors_mul f g xs :
  signed_factors (fun i => f i*g i) xs=signed_factors f xs*signed_factors g xs.
Proof. induction xs as [|[k []] xs ih]; cbn [signed_factors]; rewrite ?ih,?Rinv_mult;ring. Qed.

Local Lemma signed_factors_nat u ps n :
  signed_factors (fun k => INR (u k)) (signed_indices ps n)=
  INR(fst(signed_cofactor_product u ps n))/INR(snd(signed_cofactor_product u ps n)).
Proof.
  revert n. induction ps as [|p ps ih];intro n.
  - cbn. unfold Rdiv. rewrite Rinv_1. ring.
  - rewrite signed_factors_step,!ih. cbn [signed_cofactor_product].
    destruct (signed_cofactor_product u ps n), (signed_cofactor_product u ps (n/p)%nat).
    cbn [fst snd]. rewrite !mult_INR. unfold Rdiv. rewrite !Rinv_mult,Rinv_inv. ring.
Qed.

Local Lemma signed_factors_power r (u : nat -> nat) ps n :
  signed_factors (fun k => r^u k) (signed_indices ps n)=
  r^fst(signed_cofactor_sum u ps n)/r^snd(signed_cofactor_sum u ps n).
Proof.
  revert n. induction ps as [|p ps ih];intro n.
  - cbn. unfold Rdiv. rewrite Rinv_1;ring.
  - rewrite signed_factors_step,!ih. cbn [signed_cofactor_sum].
    destruct (signed_cofactor_sum u ps n), (signed_cofactor_sum u ps (n/p)%nat).
    cbn [fst snd]. rewrite !pow_add. unfold Rdiv. rewrite !Rinv_mult,Rinv_inv. ring.
Qed.

Local Lemma signed_factors_constant c ps n (many : ps<>nil) (nz : c<>0) :
  signed_factors (fun _ => c) (signed_indices ps n)=1.
Proof.
  revert n many. induction ps as [|p ps ih];intros n many; [contradiction|].
  rewrite signed_factors_step. destruct ps; [cbn;field;auto|rewrite !ih by discriminate;field].
Qed.

Local Lemma prime_list_valid n (hn : (0<n)%nat) : prime_list_at (index_prime_list n) n.
Proof. split; [apply NoDup_filter,seq_NoDup|]. apply Forall_forall;intros p mem. now apply index_prime_list_spec. Qed.

Theorem fib_lcm_factor_binet n (hn : (1<n)%nat) :
  INR (lcm_factor fib n)=golden_root^(euler_totient n)*
    signed_factors binet_error (signed_indices (index_prime_list n) n).
Proof.
  assert (pos : (0<n)%nat) by lia.
  pose proof (prime_list_valid n pos) as valid.
  assert (fact : forall m, (0<m)%nat -> fib m=cofactor_prefix (lcm_factor fib) nil m m).
  { intros m hm. rewrite cofactor_unfiltered. now apply fib_lcm_factorization. }
  pose proof (cofactor_partial_inversion fib (lcm_factor fib) fact _ n pos valid) as eq.
  rewrite cofactor_complete in eq by lia.
  pose proof (proj2 (signed_cofactor_pos fib cut_fib_pos _ n pos valid)) as denom.
  set (xs:=signed_indices (index_prime_list n) n).
  assert (natprod : signed_factors (fun k => INR (fib k)) xs=INR(lcm_factor fib n)).
  { unfold xs. rewrite signed_factors_nat,eq,mult_INR. field. apply not_0_INR;lia. }
  assert (power : signed_factors (fun k => golden_root^k) xs=golden_root^(euler_totient n)).
  { unfold xs. rewrite (signed_factors_power golden_root (fun k=>k)).
    pose proof (totient_moebius_sum n pos) as tot.
    destruct (signed_cofactor_sum (fun k=>k) (index_prime_list n) n).
    cbn [fst snd]. rewrite tot,pow_add. field. apply pow_nonzero. destruct golden_bounds;lra. }
  assert (many : index_prime_list n<>nil).
  { destruct (term_has_prime n hn) as [p [pr hit]].
    assert (mem : In p (index_prime_list n)) by (apply index_prime_list_spec;auto).
    intro empty;rewrite empty in mem;contradiction. }
  assert (constant : signed_factors (fun _ => /sqrt 5) xs=1).
  { apply signed_factors_constant; [exact many|apply Rinv_neq_0_compat;pose proof (sqrt_lt_R0 5 ltac:(lra));lra]. }
  rewrite <-natprod. rewrite (signed_factors_ext _ _ fib_binet_split).
  change (signed_factors (pow golden_root) xs=golden_root^euler_totient n) in power.
  unfold Rdiv. rewrite !signed_factors_mul,power,constant. ring.
Qed.

Local Open Scope nat_scope.
Local Lemma signed_index_keys p ps n :
  map fst (signed_indices (p::ps) n)=map fst (signed_indices ps n)++map fst (signed_indices ps (n/p)).
Proof. cbn [signed_indices]. rewrite map_app,map_map. reflexivity. Qed.

(* An omitted prime cannot divide the cofactor removed from n. *)
Local Lemma signed_index_spec ps n k (hn : 0<n) (valid : prime_list_at ps n)
  (mem : In k (map fst (signed_indices ps n))) :
  0<k /\ Nat.divide k n /\ forall q, term_prime q -> ~In q ps -> ~Nat.divide q (n/k).
Proof.
  revert n k hn valid mem. induction ps as [|p ps ih];intros n k hn valid mem.
  - cbn in mem. destruct mem as [<-|[]]. split; [assumption|]. split; [apply Nat.divide_refl|].
    intros q [big _] _ hit. rewrite Nat.div_same in hit by lia. apply Nat.divide_pos_le in hit;lia.
  - destruct (cofactor_lists _ _ _ valid hn) as [pp [hm [eq [fresh [v w]]]]].
    rewrite signed_index_keys,in_app_iff in mem. destruct mem as [top|bottom].
    + destruct (ih n k hn v top) as [kp [hit clean]]. repeat split;try assumption.
      intros q pr absent. apply clean; [exact pr|intro mem; apply absent; now right].
    + destruct (ih (n/p) k hm w bottom) as [kp [[t kt] clean]].
      assert (nk : n=(p*t)*k) by nia.
      split; [assumption|]. split; [now exists (p*t)|].
      intros q pr absent hit. rewrite nk,Nat.div_mul in hit by lia.
      assert (miss : ~Nat.divide q p).
      { intro qp. destruct (proj2 pp q qp); [destruct pr;lia|subst;apply absent;now left]. }
      assert (cp : Nat.gcd q p=1) by (rewrite Nat.gcd_comm; now apply totient_prime_unit).
      assert (rest : ~In q ps) by (intro inside;apply absent;now right).
      specialize (clean q pr rest). rewrite kt,Nat.div_mul in clean by lia.
      exact (clean (Nat.gauss q p t hit cp)).
Qed.

Local Lemma signed_indices_distinct ps n (hn : 0<n) (valid : prime_list_at ps n) :
  NoDup (map fst (signed_indices ps n)).
Proof.
  revert n hn valid. induction ps as [|p ps ih];intros n hn valid.
  - cbn. constructor; [simpl;tauto|constructor].
  - destruct (cofactor_lists _ _ _ valid hn) as [pp [hm [eq [fresh [v w]]]]].
    rewrite signed_index_keys. apply NoDup_app; [now apply ih|now apply ih|].
    intros k top bottom.
    destruct (signed_index_spec ps n k hn v top) as [kp [_ clean]].
    destruct (signed_index_spec ps (n/p) k hm w bottom) as [_ [[t kt] _]].
    apply (clean p pp fresh). replace n with ((p*t)*k) by nia.
    rewrite Nat.div_mul by lia. apply Nat.divide_factor_l.
Qed.

Local Open Scope R_scope.
Local Lemma binet_local_floor k (reverse : bool) (kp : (0<k)%nat) :
  1-(2/5)^k <= (if reverse then /binet_error k else binet_error k).
Proof.
  destruct golden_bounds as [low [upper neg]].
  assert (sum : golden_root+golden_conjugate=1) by (unfold golden_root,golden_conjugate;lra).
  assert (ratio : Rabs(golden_conjugate/golden_root)<=2/5).
  { unfold Rdiv. rewrite Rabs_mult,(Rabs_left _ neg), Rabs_right.
    - apply (Rmult_le_reg_r golden_root); [lra|].
      replace (-golden_conjugate * /golden_root * golden_root) with (-golden_conjugate) by (field;lra). lra.
    - left;apply Rinv_0_lt_compat;lra. }
  assert (abs_pow : forall (x:R) j, Rabs(x^j)=(Rabs x)^j).
  { intros x j; induction j; [apply Rabs_R1|cbn [pow];now rewrite Rabs_mult,IHj]. }
  assert (ab : Rabs((golden_conjugate/golden_root)^k)<=(2/5)^k).
  { rewrite abs_pow. apply pow_incr. split; [apply Rabs_pos|exact ratio]. }
  pose proof (pow_lt_1_compat (2/5) k ltac:(lra) kp) as bound.
  set (x:=(golden_conjugate/golden_root)^k) in *. set (r:=(2/5)^k) in *.
  pose proof (Rle_abs x); pose proof (Rle_abs (-x)). rewrite Rabs_Ropp in *.
  unfold binet_error;fold x. destruct reverse; [|lra].
  apply (Rmult_le_reg_r (1-x)); [lra|]. rewrite Rinv_l by lra.
  assert (mul : (1-r)*(1-x)<=(1-r)*(1+r)) by (apply Rmult_le_compat_l;lra).
  nra.
Qed.

Local Fixpoint geometric_error (xs : list nat) : R :=
  match xs with nil => 0 | k::rest => (2/5)^k+geometric_error rest end.

Local Lemma geometric_error_pos xs : 0<=geometric_error xs.
Proof. induction xs as [|k xs ih]; cbn [geometric_error]; [lra|pose proof (pow_le (2/5) k ltac:(lra));lra]. Qed.

Local Lemma signed_list_floor xs (pos : forall k, In k (map fst xs) -> (0<k)%nat) :
  1-geometric_error (map fst xs)<=signed_factors binet_error xs /\ 0<=signed_factors binet_error xs.
Proof.
  induction xs as [|[k b] xs ih]; [cbn; lra|].
  assert (kp : (0<k)%nat) by (apply pos;now left).
  specialize (ih (fun i inside => pos i (or_intror inside))).
  pose proof (binet_local_floor k b kp) as floor.
  pose proof (pow_lt_1_compat (2/5) k ltac:(lra) kp) as rb.
  pose proof (geometric_error_pos (map fst xs)) as es.
  cbn [map fst geometric_error signed_factors].
  set (r:=(2/5)^k) in *. set (s:=geometric_error (map fst xs)) in *.
  set (v:=if b then /binet_error k else binet_error k) in *.
  set (w:=signed_factors binet_error xs) in *.
  split; [|apply Rmult_le_pos;lra].
  assert (one : (1-r)*(1-s)<=(1-r)*w) by (apply Rmult_le_compat_l;lra).
  assert (two : (1-r)*w<=v*w) by (apply Rmult_le_compat_r;lra).
  nra.
Qed.

Local Lemma geometric_error_append xs ys :
  geometric_error (xs++ys)=geometric_error xs+geometric_error ys.
Proof. induction xs; cbn [app geometric_error]; [ring|rewrite IHxs;ring]. Qed.

Local Lemma geometric_error_subset xs ys (unique : NoDup xs) (sub : incl xs ys) :
  geometric_error xs<=geometric_error ys.
Proof.
  revert ys sub. induction unique as [|k xs fresh nd ih];intros ys sub.
  - apply geometric_error_pos.
  - assert (hit : In k ys) by (apply sub;now left). apply in_split in hit as [l [r eq]]. subst ys.
    assert (rest : incl xs (l++r)).
    { intros i m. specialize (sub i (or_intror m)). rewrite in_app_iff in *. cbn in sub.
      destruct sub as [a|[eq|b]]; auto. subst;contradiction. }
    specialize (ih _ rest). rewrite geometric_error_append in *. cbn [geometric_error]. lra.
Qed.

Local Lemma geometric_error_segment n :
  geometric_error (List.seq 1 n)=2/3*(1-(2/5)^n).
Proof.
  induction n; [cbn;field|].
  rewrite seq_S,geometric_error_append,IHn. cbn [geometric_error].
  replace (1+n)%nat with (S n) by lia. cbn [pow]. field.
Qed.

Theorem fib_lcm_factor_growth n (hn : (1<n)%nat) :
  golden_root^(euler_totient n)/3<=INR(lcm_factor fib n).
Proof.
  assert (pos : (0<n)%nat) by lia. pose proof (prime_list_valid n pos) as valid.
  set (xs:=signed_indices (index_prime_list n) n).
  assert (between : forall k, In k (map fst xs) -> (0<k<=n)%nat).
  { intros k mem. destruct (signed_index_spec _ n k pos valid mem) as [kp [hit _]].
    split; [exact kp|now apply Nat.divide_pos_le]. }
  assert (sub : incl (map fst xs) (List.seq 1 n)).
  { intros k mem. apply in_seq. specialize (between k mem); lia. }
  pose proof (geometric_error_subset _ _ (signed_indices_distinct _ n pos valid) sub) as err.
  rewrite geometric_error_segment in err. fold xs in err.
  pose proof (signed_list_floor xs (fun k mem => proj1 (between k mem))) as prod.
  pose proof (pow_le (2/5) n ltac:(lra)).
  assert (floor : 1/3<=signed_factors binet_error xs) by lra.
  rewrite fib_lcm_factor_binet by exact hn. fold xs.
  replace (golden_root^euler_totient n/3) with (golden_root^euler_totient n*(1/3)) by field.
  apply Rmult_le_compat_l; [apply pow_le;destruct golden_bounds;lra|exact floor].
Qed.

Theorem fib_lcm_factor_gt_double n (large : (256<n)%nat) : (2*n<lcm_factor fib n)%nat.
Proof.
  pose proof (lt_INR _ _ (totient_exponential_threshold n large)) as threshold.
  rewrite !mult_INR,!pow_INR in threshold. set (k:=euler_totient n) in *.
  replace (INR 6) with 6 in threshold by (simpl;ring).
  replace (INR 2) with 2 in threshold by (simpl;ring).
  replace (INR 3) with 3 in threshold by (simpl;ring).
  assert (ratio : 2*INR n<(3/2)^k/3).
  { unfold Rdiv. rewrite Rpow_mult_distr,pow_inv.
    apply (Rmult_lt_reg_r (3*2^k)); [pose proof (pow_lt 2 k ltac:(lra));lra|].
    replace (3^k*/2^k*/3*(3*2^k)) with (3^k) by (field;apply pow_nonzero;lra). lra. }
  assert (le : (3/2)^k<=golden_root^k) by (apply pow_incr; destruct golden_bounds;lra).
  pose proof (fib_lcm_factor_growth n ltac:(lia)) as bound; fold k in bound.
  apply INR_lt. rewrite mult_INR. replace (INR 2) with 2 by (simpl;ring);lra.
Qed.

Local Open Scope nat_scope.
Theorem fibonacci_carmichael n (hn : 12<n) : exists p, term_prime p /\ first_zero_index p n.
Proof.
  destruct (le_dec n 256) as [small|large].
  - apply (proj2 (primitive_divisors_through_256 n ltac:(lia) small)); lia.
  - apply fib_lcm_factor_certificate; [lia|]. intro hit.
    pose proof (Nat.divide_pos_le _ (2*n) ltac:(lia) hit).
    pose proof (fib_lcm_factor_gt_double n ltac:(lia)); lia.
Qed.

Theorem fibonacci_primitive_iff n (hn : 0<n) :
  (exists p, term_prime p /\ first_zero_index p n) <-> n<>1 /\ n<>2 /\ n<>6 /\ n<>12.
Proof.
  destruct (le_dec n 256) as [small|large]; [now apply primitive_divisors_through_256|].
  split; [intros;lia|intros; apply fibonacci_carmichael;lia].
Qed.

Theorem primitive_sieve_exceptions n ks (hn : 0<n) (cuts : prime_cuts n ks) :
  fib_sieve ks (fib n)=1 <-> n=1 \/ n=2 \/ n=6 \/ n=12.
Proof.
  rewrite <-(proper_divisor_sieve_agrees n ks hn cuts).
  pose proof (proper_divisor_sieve_detects n hn) as sieve.
  rewrite fibonacci_primitive_iff in sieve by lia. lia.
Qed.

Theorem lucas_primitive_iff n (hn : 0<n) :
  (exists p, term_prime p /\ first_lucas_index p n) <-> n<>1 /\ n<>3 /\ n<>6.
Proof.
  pose proof (fibonacci_primitive_iff (2*n) ltac:(lia)) as fib_class.
  split.
  - intros [p [pr first]]. apply (lucas_primitive_rank p n pr hn) in first.
    assert (ex : exists q, term_prime q /\ first_zero_index q (2*n)) by (exists p;auto).
    apply fib_class in ex;lia.
  - intro ok. destruct (proj2 fib_class ltac:(lia)) as [p [pr first]].
    exists p; split; [exact pr|now apply (lucas_primitive_rank p n pr hn)].
Qed.

Theorem lucas_positive_primitive_iff n (hn : 0<n) :
  (exists p, term_prime p /\ first_positive_lucas_index p n) <-> n<>1 /\ n<>6.
Proof.
  pose proof (fibonacci_primitive_iff (2*n) ltac:(lia)) as fib_class.
  split.
  - intros [p [pr first]]. apply (lucas_positive_primitive_rank p n pr hn) in first.
    destruct first as [rank|special]; [|lia].
    assert (ex : exists q, term_prime q /\ first_zero_index q (2*n)) by (exists p;auto).
    apply fib_class in ex;lia.
  - intro ok. destruct (Nat.eq_dec n 3) as [three|ne].
    + assert (pr : term_prime 2) by (apply prime_by_remainders; [lia|reflexivity]).
      exists 2. split; [exact pr|apply (lucas_positive_primitive_rank 2 n pr hn);auto].
    + destruct (proj2 fib_class ltac:(lia)) as [p [pr rank]].
      exists p. split; [exact pr|apply (lucas_positive_primitive_rank p n pr hn);auto].
Qed.

Fixpoint fib_list_lcm (ms : list nat) : nat :=
  match ms with nil => 1 | m::rest => Nat.lcm (fib m) (fib_list_lcm rest) end.

Theorem fib_prime_power_rank_iff n :
  (exists p e, term_prime p /\ first_zero_index (p^S e) n) <-> 3<=n.
Proof.
  split.
  - intros [p [e [pr [pos [hit _]]]]].
    assert (big : 1<p^S e) by (apply Nat.pow_gt_1; [apply pr|lia]).
    destruct n as [|[|[|n]]]; try lia; change (Nat.divide (p^S e) 1) in hit;
      apply Nat.divide_1_r in hit;lia.
  - intro hn. assert (two : term_prime 2) by (apply prime_by_remainders; [lia|reflexivity]).
    destruct (Nat.eq_dec n 6) as [->|six]; [exists 2,2; split; [exact two|exact (two_power_rank 2)]|].
    destruct (Nat.eq_dec n 12) as [->|twelve]; [exists 2,3; split; [exact two|exact (two_power_rank 3)]|].
    destruct (proj2 (fibonacci_primitive_iff n ltac:(lia)) ltac:(lia)) as [p [pr first]].
    exists p,0. rewrite Nat.pow_1_r;auto.
Qed.

Local Lemma cover_power_lcm p e a b (pr : term_prime p) :
  Nat.divide (p^e) (Nat.lcm a b) <-> Nat.divide (p^e) a \/ Nat.divide (p^e) b.
Proof.
  destruct a as [|a]; [rewrite Nat.lcm_0_l; intuition apply Nat.divide_0_r|].
  destruct b as [|b]; [rewrite Nat.lcm_0_r; intuition apply Nat.divide_0_r|].
  assert (lp : 0<Nat.lcm (S a) (S b)) by (apply Nat.neq_0_lt_0; rewrite Nat.lcm_eq_0;lia).
  pose proof (proj1 pr) as big.
  rewrite !power_depth_test by lia. fold (valuation p (Nat.lcm (S a) (S b))) (valuation p (S a)) (valuation p (S b)).
  rewrite lcm_val_lcm by auto with arith. lia.
Qed.

Local Lemma cover_power_list p e ms (pr : term_prime p) :
  Nat.divide (p^S e) (fib_list_lcm ms) <-> exists m, In m ms /\ Nat.divide (p^S e) (fib m).
Proof.
  induction ms as [|k ms ih].
  - cbn [fib_list_lcm]. split; [intro h;apply Nat.divide_1_r in h;pose proof (Nat.pow_gt_1 p (S e) (proj1 pr) ltac:(lia));lia|intros [m [[] _]]].
  - cbn [fib_list_lcm]. rewrite cover_power_lcm,ih by exact pr. cbn [In].
    split; [intros [h|[m [mem d]]]; [exists k|exists m];auto|intros [m [[<-|mem] d]]; [now left|right;now exists m]].
Qed.

Local Lemma cover_member m ms (mem : In m ms) : Nat.divide (fib m) (fib_list_lcm ms).
Proof.
  induction ms as [|k ms ih]; [contradiction|]. destruct mem as [<-|mem]; cbn [fib_list_lcm].
  - apply Nat.divide_lcm_l.
  - eapply Nat.divide_trans; [now apply ih|apply Nat.divide_lcm_r].
Qed.

Local Lemma cover_zero ms : fib_list_lcm ms=0 <-> In 0 ms.
Proof.
  induction ms as [|k ms ih]; [cbn;lia|]. cbn [fib_list_lcm In]. rewrite Nat.lcm_eq_0,ih.
  destruct k; [cbn;tauto|pose proof (cut_fib_pos (S k) ltac:(lia));intuition lia].
Qed.

Theorem fib_dvd_list_lcm n ms :
  Nat.divide (fib n) (fib_list_lcm ms) <-> n=1 \/ n=2 \/ exists m, In m ms /\ Nat.divide n m.
Proof.
  split.
  - intro h. destruct n as [|[|[|j]]]; [|now left|now right;left|].
    + right;right;exists 0. split; [apply cover_zero; apply Nat.divide_0_l;exact h|apply Nat.divide_refl].
    + right;right. set (n:=S(S(S j))) in *. destruct (proj2 (fib_prime_power_rank_iff n) ltac:(unfold n;lia)) as [p [e [pr first]]].
      destruct (proj2 first) as [hit _]. pose proof (Nat.divide_trans _ _ _ hit h) as all.
      apply (cover_power_list p e ms pr) in all as [m [mem d]].
      exists m. split; [assumption|now apply (fib_rank_test _ _ first)].
  - intros [->|[->|[m [mem idx]]]]; [apply Nat.divide_1_l|apply Nat.divide_1_l|].
    eapply Nat.divide_trans; [apply fib_dvd_of_index;exact idx|now apply cover_member].
Qed.

Theorem fib_list_lcm_dvd_iff xs ys :
  Nat.divide (fib_list_lcm xs) (fib_list_lcm ys) <->
  forall n, In n xs -> n=1 \/ n=2 \/ exists m, In m ys /\ Nat.divide n m.
Proof.
  induction xs as [|k xs ih]; [cbn;split; [tauto|intros;apply Nat.divide_1_l]|].
  cbn [fib_list_lcm In]. rewrite Nat.lcm_divide_iff,fib_dvd_list_lcm,ih.
  split; [intros [h tail] n [<-|m];auto|intro all;split; [apply (all k);now left|intros n m;apply all;now right]].
Qed.

Theorem fib_list_lcm_redundant n ms :
  fib_list_lcm (n::ms)=fib_list_lcm ms <-> n=1 \/ n=2 \/ exists m, In m ms /\ Nat.divide n m.
Proof.
  rewrite <-fib_dvd_list_lcm. cbn [fib_list_lcm]. split.
  - intro eq. rewrite <-eq. apply Nat.divide_lcm_l.
  - intro hit. apply Nat.divide_antisym; [apply Nat.lcm_least;auto using Nat.divide_refl|apply Nat.divide_lcm_r].
Qed.

Local Lemma cover_prefix n : prefix_lcm fib n=fib_list_lcm (List.seq 1 n).
Proof.
  assert (append : forall xs ys, fib_list_lcm (xs++ys)=Nat.lcm (fib_list_lcm xs) (fib_list_lcm ys)).
  { induction xs;intros ys;cbn [app fib_list_lcm]; [now rewrite Nat.lcm_1_l|now rewrite IHxs,Nat.lcm_assoc]. }
  induction n; [reflexivity|]. cbn [prefix_lcm]. rewrite seq_S,append,IHn.
  cbn [fib_list_lcm]. now rewrite Nat.lcm_1_r.
Qed.

Theorem fib_prefix_lcm_strict n : prefix_lcm fib n<prefix_lcm fib (S n) <-> 2<=n.
Proof.
  assert (test : Nat.divide (fib (S n)) (prefix_lcm fib n) <-> n<2).
  { rewrite cover_prefix,fib_dvd_list_lcm. split.
    - intros [one|[two|[m [mem hit]]]]; try lia. apply in_seq in mem. apply Nat.divide_pos_le in hit;lia.
    - intro small. lia. }
  pose proof (prefix_lcm_pos fib cut_fib_pos (S n)) as pos.
  cbn [prefix_lcm] in pos |- *. set (a:=prefix_lcm fib n) in *. set (b:=fib (S n)) in *.
  pose proof (Nat.divide_pos_le _ _ pos (Nat.divide_lcm_l a b)).
  assert (eq : Nat.lcm a b=a <-> Nat.divide b a).
  { split; [intro same;rewrite <-same;apply Nat.divide_lcm_r|intro d;apply Nat.divide_antisym;auto using Nat.lcm_least,Nat.divide_refl,Nat.divide_lcm_l]. }
  rewrite test in eq. lia.
Qed.

Definition reduced_fib_indices (xs : list nat) :=
  forall x, In x xs -> x<>1 /\ x<>2 /\ forall z, In z xs -> Nat.divide x z -> x=z.

Theorem fib_list_lcm_antichain_unique xs ys :
  reduced_fib_indices xs -> reduced_fib_indices ys ->
  (fib_list_lcm xs=fib_list_lcm ys <-> forall n, In n xs <-> In n ys).
Proof.
  intros hx hy.
  assert (incl : forall a b, reduced_fib_indices a -> reduced_fib_indices b ->
    Nat.divide (fib_list_lcm a) (fib_list_lcm b) ->
    Nat.divide (fib_list_lcm b) (fib_list_lcm a) -> forall x, In x a -> In x b).
  { intros a b ha hb ab ba x mem. destruct (ha x mem) as [one [two maximal]].
    destruct (proj1 (fib_list_lcm_dvd_iff a b) ab x mem) as [h|[h|[y [ym xy]]]]; try contradiction.
    destruct (hb y ym) as [yone [ytwo _]].
    destruct (proj1 (fib_list_lcm_dvd_iff b a) ba y ym) as [h|[h|[z [zm yz]]]]; try contradiction.
    assert (x=z) by (apply maximal;auto;eapply Nat.divide_trans;eassumption).
    subst z. now rewrite (Nat.divide_antisym _ _ xy yz). }
  split.
  - intros eq n. assert (ab : Nat.divide (fib_list_lcm xs) (fib_list_lcm ys)) by (rewrite eq;apply Nat.divide_refl).
    assert (ba : Nat.divide (fib_list_lcm ys) (fib_list_lcm xs)) by (rewrite eq;apply Nat.divide_refl).
    split; eapply incl;eassumption.
  - intro same. apply Nat.divide_antisym; apply fib_list_lcm_dvd_iff; intros n mem;
    right;right;exists n;split;try apply Nat.divide_refl;now apply same.
Qed.

From Stdlib Require Import Bool.
Definition sampled_first d s n :=
  0<n /\ Nat.divide d (fib (s*n)) /\
  forall k, 0<k -> Nat.divide d (fib (s*k)) -> n<=k.

Theorem sampled_rank_hits d r s t (first : first_zero_index d r) (hs : 0<s)
    (eq : s*t=Nat.lcm s r) k : Nat.divide d (fib (s*k)) <-> Nat.divide t k.
Proof.
  rewrite (fib_rank_test d r first). split.
  - intro h. apply (Nat.mul_divide_cancel_l t k s ltac:(lia)). rewrite eq.
    apply Nat.lcm_least; [apply Nat.divide_factor_l|assumption].
  - intro h. apply (Nat.divide_trans _ (Nat.lcm s r)); [apply Nat.divide_lcm_r|].
    rewrite <-eq. now apply Nat.mul_divide_mono_l.
Qed.

Theorem sampled_rank_lcm d r s n (first : first_zero_index d r) (hs : 0<s) :
  sampled_first d s n <-> s*n=Nat.lcm s r.
Proof.
  destruct (Nat.divide_lcm_l s r) as [t ht].
  assert (eq : s*t=Nat.lcm s r) by nia.
  assert (pos : 0<t).
  { pose proof (proj1 first). destruct t; [|lia].
    assert (z : Nat.lcm s r=0) by nia. apply Nat.lcm_eq_0 in z. lia. }
  pose proof (sampled_rank_hits d r s t first hs eq) as hits.
  split.
  - intros [hn [hit least]]. apply hits in hit.
    specialize (least t pos (proj2 (hits t) (Nat.divide_refl t))).
    pose proof (Nat.divide_pos_le _ _ hn hit). nia.
  - intro e. assert (n=t) by nia. subst n.
    split; [exact pos|]. split; [apply hits, Nat.divide_refl|].
    intros k hk hit. apply hits in hit. now apply Nat.divide_pos_le.
Qed.

Theorem sampled_primitive_ranks s n (hs : 0<s) (hn : 0<n) :
  (exists p, term_prime p /\ sampled_first p s n) <->
  exists r, 0<r /\ r<=s*n /\ r<>1 /\ r<>2 /\ r<>6 /\ r<>12 /\ s*n=Nat.lcm s r.
Proof.
  split.
  - intros [p [pp sample]]. pose proof sample as [pos [hit least]].
    assert (scan : forall m, (exists r, first_zero_index p r) \/
      forall k, 0<k -> k<=m -> ~Nat.divide p (fib k)).
    { induction m as [|m [found|none]]; [right; intros; lia|now left|].
      destruct (Nat.eq_dec (fib (S m) mod p) 0) as [yes|no].
      - left. exists (S m). split; [lia|]. split; [now apply Nat.Lcm0.mod_divide|].
        intros k kpos h. destruct (le_dec k m); [exfalso; exact (none k kpos l h)|lia].
      - right. intros k kpos le h. destruct (Nat.eq_dec k (S m)) as [->|lt].
        + apply no. now apply Nat.Lcm0.mod_divide.
        + exact (none k kpos ltac:(lia) h). }
    destruct (scan (s*n)) as [[r first]|none]; [|exfalso; exact (none (s*n) ltac:(nia) ltac:(lia) hit)].
    pose proof (proj1 first) as rp. pose proof (proj2 (proj2 first) (s*n) ltac:(nia) hit) as bound.
    pose proof (proj1 (fibonacci_primitive_iff r rp) (ex_intro _ p (conj pp first))) as allowed.
    exists r. apply (proj1 (sampled_rank_lcm p r s n first hs)) in sample. tauto.
  - intros [r [rp [bound [h1 [h2 [h6 [h12 eq]]]]]]].
    destruct (proj2 (fibonacci_primitive_iff r rp) ltac:(tauto)) as [p [pp first]].
    exists p. split; [exact pp|]. now apply (sampled_rank_lcm p r s n first hs).
Qed.

Local Definition sampled_allowed s n :=
  existsb (fun r => negb (Nat.eqb r 1 || Nat.eqb r 2 || Nat.eqb r 6 || Nat.eqb r 12) &&
    Nat.eqb (s*n) (Nat.lcm s r)) (List.seq 1 (s*n)).

Local Lemma sampled_allowed_spec s n : sampled_allowed s n=true <->
    exists r, 0<r /\ r<=s*n /\ r<>1 /\ r<>2 /\ r<>6 /\ r<>12 /\ s*n=Nat.lcm s r.
Proof.
  unfold sampled_allowed. rewrite existsb_exists.
  split; intros [r h]; exists r.
  all: rewrite in_seq in * || idtac.
  all: repeat rewrite ?Bool.andb_true_iff, ?Bool.negb_true_iff, ?Bool.orb_false_iff,
    ?Nat.eqb_eq, ?Nat.eqb_neq in *; intuition lia.
Qed.

Theorem sampled_primitive_iff s n (hs : 0<s) (hn : 0<n) :
  (exists p, term_prime p /\ sampled_first p s n) <->
    (s<>1 \/ (n<>1 /\ n<>2 /\ n<>6 /\ n<>12)) /\
    (s<>2 \/ (n<>1 /\ n<>6)) /\ (s<>3 \/ n<>2).
Proof.
  rewrite sampled_primitive_ranks by assumption.
  destruct (le_dec (s*n) 12) as [small|large].
  - rewrite <-sampled_allowed_spec.
    assert (s<=12 /\ n<=12) by nia.
    do 13 (destruct s as [|s]; [try lia; do 13 (destruct n as [|n]; [vm_compute in *; intuition lia|]); lia|]).
    lia.
  - assert (eq : Nat.lcm s (s*n)=s*n).
    { apply Nat.divide_antisym; [apply Nat.lcm_least; [apply Nat.divide_factor_l|apply Nat.divide_refl]|apply Nat.divide_lcm_r]. }
    split; [intros; intuition nia|]. intros _. exists (s*n). intuition nia.
Qed.

Definition sampled_sieve a n ks := fib_sieve (map (Nat.mul a) ks) (fib (a*n)).

Theorem sampled_shared_divisor a m n d :
  Nat.divide d (fib (a*Nat.gcd m n)) <-> Nat.divide d (fib (a*m)) /\ Nat.divide d (fib (a*n)).
Proof. rewrite <-Nat.gcd_mul_mono_l. apply fib_shared_divisor. Qed.

Theorem sampled_rank_cofactor a d n (hn : 0<n) :
  sampled_first d a n <-> Nat.divide d (fib (a*n)) /\
    forall k q, term_prime q -> n=k*q -> ~Nat.divide d (fib (a*k)).
Proof.
  split.
  - intros [_ [hit least]]. split; [exact hit|]. intros k q [big _] eq other.
    specialize (least k ltac:(nia) other). nia.
  - intros [hit miss]. split; [exact hn|]. split; [exact hit|].
    intros m hm other. destruct (le_dec n m); [assumption|exfalso].
    set (g:=Nat.gcd n m).
    assert (small : g<n) by (pose proof (Nat.divide_pos_le _ _ hm (Nat.gcd_divide_r n m)); unfold g; lia).
    destruct (Nat.gcd_divide_l n m) as [s eq]. fold g in eq.
    destruct (term_has_prime s ltac:(nia)) as (q & pr & w & fac).
    apply (miss (g*w) q pr ltac:(nia)).
    eapply Nat.divide_trans; [apply (proj2 (sampled_shared_divisor a n m d)); auto|].
    apply fib_dvd_of_index, Nat.mul_divide_mono_l, Nat.divide_factor_l.
Qed.

Theorem sampled_sieve_divisors a n ks (ha : 0<a) (hn : 0<n) (cuts : prime_cuts n ks) d :
  Nat.divide d (sampled_sieve a n ks) <->
  Nat.divide d (fib (a*n)) /\ forall j, 0<j -> j<n -> Nat.gcd d (fib (a*j))=1.
Proof.
  assert (fp : 0<fib (a*n)) by (apply cut_fib_pos; nia).
  unfold sampled_sieve. rewrite fib_sieve_divisors by exact fp. split.
  - intros [div clean]. split; [exact div|]. intros j hj lt.
    set (g:=Nat.gcd d (fib (a*j))). destruct (Nat.eq_dec g 1); [assumption|].
    assert (gp : 0<g) by (destruct g eqn:e; [unfold g in e; apply Nat.gcd_eq_0 in e;
      pose proof (cut_fib_pos (a*j) ltac:(nia)); lia|lia]).
    destruct (term_has_prime g ltac:(lia)) as (p & pp & pg).
    assert (pd : Nat.divide p d) by (eapply Nat.divide_trans; [exact pg|apply Nat.gcd_divide_l]).
    assert (pj : Nat.divide p (fib (a*j))) by (eapply Nat.divide_trans; [exact pg|apply Nat.gcd_divide_r]).
    assert (first : sampled_first p a n).
    { apply (proj2 (sampled_rank_cofactor a p n hn)). split; [exact (Nat.divide_trans p d _ pd div)|].
      intros k q pq eq hit. assert (mem : In k ks) by (apply cuts; now exists q).
      pose proof (Nat.gcd_greatest _ _ _ pd hit) as common. rewrite (clean (a*k) (in_map (Nat.mul a) ks k mem)) in common.
      apply Nat.divide_1_r in common. destruct pp; lia. }
    destruct first as [_ [_ least]]. specialize (least _ hj pj). lia.
  - intros [div clean]. split; [assumption|]. intros index mem. apply in_map_iff in mem. destruct mem as [k [<- mem]]. apply cuts in mem.
    destruct mem as (q & [gt _] & eq); apply clean; nia.
Qed.

Theorem sampled_sieve_prime_powers a n ks (ha : 0<a) (hn : 0<n) (cuts : prime_cuts n ks) p (pp : term_prime p) e :
  Nat.divide (p^S e) (sampled_sieve a n ks) <-> Nat.divide (p^S e) (fib (a*n)) /\ sampled_first p a n.
Proof.
  assert (base : Nat.divide p (p^S e)) by (rewrite Nat.pow_succ_r'; apply Nat.divide_factor_l).
  rewrite sampled_sieve_divisors by assumption. split.
  - intros [full clean]. split; [exact full|]. split; [exact hn|]. split.
    + eapply Nat.divide_trans; eauto.
    + intros j hj pj. destruct (le_dec n j); [assumption|].
      pose proof (Nat.gcd_greatest _ _ _ base pj) as common. rewrite (clean j hj ltac:(lia)) in common.
      apply Nat.divide_1_r in common. destruct pp; lia.
  - intros [full [_ [_ least]]]. split; [exact full|]. intros j hj lt.
    assert (cp : Nat.gcd (fib (a*j)) p=1).
    { destruct (proj2 pp _ (Nat.gcd_divide_r (fib (a*j)) p)) as [one|eq]; [exact one|].
      pose proof (Nat.gcd_divide_l (fib (a*j)) p) as hit. rewrite eq in hit. specialize (least _ hj hit). lia. }
    set (g:=Nat.gcd (p^S e) (fib (a*j))).
    assert (cg : Nat.gcd g p=1).
    { apply Nat.divide_1_r. rewrite <-cp. apply Nat.gcd_greatest; [eapply Nat.divide_trans; [apply Nat.gcd_divide_l|apply Nat.gcd_divide_r]|apply Nat.gcd_divide_r]. }
    apply Nat.divide_1_r, (proj1 (lte_cancel_power g p cg (S e) 1)).
    rewrite Nat.mul_1_r. apply Nat.gcd_divide_l.
Qed.

Local Lemma sampled_sieve_unit a n ks (ha : 0<a) (hn : 0<n) (cuts : prime_cuts n ks) :
  sampled_sieve a n ks=1 <-> ~(exists p, term_prime p /\ sampled_first p a n).
Proof.
  set (r:=sampled_sieve a n ks).
  assert (test : forall p, term_prime p -> (Nat.divide p r <-> sampled_first p a n)).
  { intros p pp. pose proof (sampled_sieve_prime_powers a n ks ha hn cuts p pp 0) as t.
    rewrite Nat.pow_1_r in t. fold r in t. split; [intro h; now apply t in h|intro h; apply t; split; [apply h|exact h]]. }
  split.
  - intros eq (p & pp & first). apply (test p pp) in first. rewrite eq in first.
    apply Nat.divide_1_r in first. destruct pp; lia.
  - intro no. destruct (Nat.eq_dec r 1); [assumption|].
    assert (fp : 0<fib (a*n)) by (apply cut_fib_pos; nia).
    assert (rp : 0<r).
    { destruct (Nat.eq_dec r 0) as [eq|ne]; [|lia].
      assert (z : Nat.divide 0 r) by (rewrite eq; apply Nat.divide_refl).
      apply (sampled_sieve_divisors a n ks ha hn cuts 0) in z; destruct z as [z _].
      apply Nat.divide_0_l in z; lia. }
    destruct (term_has_prime r ltac:(lia)) as (p & pp & hit).
    exfalso. apply no. exists p; split; [assumption|now apply test].
Qed.

Theorem sampled_sieve_unit_iff a n ks (ha : 0<a) (hn : 0<n) (cuts : prime_cuts n ks) :
  sampled_sieve a n ks=1 <->
    (a=1 /\ (n=1 \/ n=2 \/ n=6 \/ n=12)) \/ (a=2 /\ (n=1 \/ n=6)) \/ (a=3 /\ n=2).
Proof.
  rewrite (sampled_sieve_unit a n ks ha hn cuts), (sampled_primitive_iff a n ha hn).
  lia.
Qed.

Theorem sampled_sieve_stride_multiple a b n xs ys (ha : 0<a) (hb : 0<b) (hn : 0<n)
    (fine : prime_cuts (b*n) xs) (coarse : prime_cuts n ys) :
  Nat.divide (sampled_sieve a (b*n) xs) (sampled_sieve (a*b) n ys).
Proof.
  set (d:=sampled_sieve a (b*n) xs).
  destruct (proj1 (sampled_sieve_divisors a (b*n) xs ha ltac:(nia) fine d)
    (Nat.divide_refl d)) as [full clean].
  apply (sampled_sieve_divisors (a*b) n ys ltac:(nia) hn coarse).
  split; [now rewrite <-Nat.mul_assoc|]. intros j hj lt. rewrite <-Nat.mul_assoc.
  apply clean; nia.
Qed.
Theorem sampled_sieve_cofactors a n ks (ha : 0<a) (hn : 0<n) (cuts : prime_cuts n ks) d :
  Nat.divide d (sampled_sieve a n ks) <-> Nat.divide d (fib (a*n)) /\
    forall q, term_prime q -> Nat.divide q n -> Nat.gcd d (fib (a*n/q))=1.
Proof.
  unfold sampled_sieve. rewrite fib_sieve_divisors by (apply cut_fib_pos; nia).
  assert (index : forall q k, term_prime q -> n=k*q -> a*n/q=a*k).
  { intros q k pp ->. rewrite Nat.mul_assoc, Nat.div_mul by (destruct pp; lia). reflexivity. }
  split.
  - intros [full clean]. split; [exact full|]. intros q pp [k eq].
    assert (mem : In k ks) by (apply cuts; exists q; auto).
    rewrite (index q k pp eq). exact (clean (a*k) (in_map (Nat.mul a) ks k mem)).
  - intros [full clean]. split; [exact full|]. intros i mem. apply in_map_iff in mem.
    destruct mem as [k [<- mem]]. apply cuts in mem. destruct mem as [q [pp eq]].
    rewrite <-(index q k pp eq). apply clean; [exact pp|now exists k].
Qed.

Theorem sampled_sieve_same_support a b n m xs ys (ha : 0<a) (hb : 0<b) (hn : 0<n) (hm : 0<m)
    (cx : prime_cuts n xs) (cy : prime_cuts m ys) (target : a*n=b*m)
    (support : forall q, term_prime q -> (Nat.divide q n <-> Nat.divide q m)) :
  sampled_sieve a n xs=sampled_sieve b m ys.
Proof.
  assert (test : forall d, Nat.divide d (sampled_sieve a n xs) <-> Nat.divide d (sampled_sieve b m ys)).
  { intro d. rewrite (sampled_sieve_cofactors a n xs ha hn cx),
      (sampled_sieve_cofactors b m ys hb hm cy),target.
    split; intros [full clean]; split; try assumption; intros q pp hit; apply clean;
      [exact pp|now apply (support q pp)|exact pp|now apply (support q pp)]. }
  apply Nat.divide_antisym; apply test, Nat.divide_refl.
Qed.

Theorem sampled_sieve_gcd a b c n m xs ys zs (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hn : 0<n) (hm : 0<m) (cx : prime_cuts n xs) (cy : prime_cuts m ys)
    (cz : prime_cuts (Nat.lcm n m) zs) (same : a*n=b*m) (target : a*n=c*Nat.lcm n m) :
  Nat.gcd (sampled_sieve a n xs) (sampled_sieve b m ys)=sampled_sieve c (Nat.lcm n m) zs.
Proof.
  assert (pos : 0<Nat.lcm n m) by (apply Nat.neq_0_lt_0; rewrite Nat.lcm_eq_0; lia).
  assert (support : forall q, term_prime q ->
    (Nat.divide q (Nat.lcm n m) <-> Nat.divide q n \/ Nat.divide q m)).
  { intros q pp. pose proof (cover_power_lcm q 1 n m pp) as h. now rewrite Nat.pow_1_r in h. }
  assert (test : forall d, Nat.divide d (Nat.gcd (sampled_sieve a n xs) (sampled_sieve b m ys)) <->
    Nat.divide d (sampled_sieve c (Nat.lcm n m) zs)).
  { assert (both : forall d x y, Nat.divide d (Nat.gcd x y) <-> Nat.divide d x /\ Nat.divide d y).
    { intros d x y. split; [intro div; split; eapply Nat.divide_trans; [exact div|apply Nat.gcd_divide_l|exact div|apply Nat.gcd_divide_r]|intros [dx dy]; now apply Nat.gcd_greatest]. }
    intro d. rewrite both, (sampled_sieve_cofactors a n xs ha hn cx),
      (sampled_sieve_cofactors b m ys hb hm cy), (sampled_sieve_cofactors c _ zs hc pos cz),
      <-same, <-target.
    split.
    - intros [[full left] [_ right]]. split; [exact full|]. intros q pp hit. apply (support q pp) in hit.
      destruct hit; [apply left|apply right]; assumption.
    - intros [full clean]. split; split; try assumption; intros q pp hit; apply clean;
        [exact pp|apply (support q pp); now left|exact pp|apply (support q pp); now right]. }
  apply Nat.divide_antisym; apply test, Nat.divide_refl.
Qed.

Definition fib_rank_basis h : list nat :=
  if (h=?1) || (h=?2) then nil else if h=?6 then 3::nil else if h=?12 then 3::4::nil else h::nil.

Theorem fib_rank_basis_witnesses h r (hh : 0<h) (mem : In r (fib_rank_basis h)) :
  Nat.divide r h /\ exists p, term_prime p /\ first_zero_index p r.
Proof.
  unfold fib_rank_basis in mem.
  destruct (h=?1) eqn:e1, (h=?2) eqn:e2; cbn [orb] in mem; try contradiction.
  apply Nat.eqb_neq in e1,e2. destruct (h=?6) eqn:e6.
  - apply Nat.eqb_eq in e6. subst h. destruct mem as [<-|[]].
    split; [now exists 2|apply fibonacci_primitive_iff; lia].
  - apply Nat.eqb_neq in e6. destruct (h=?12) eqn:e12.
    + apply Nat.eqb_eq in e12. subst h. destruct mem as [<-|[<-|[]]].
      * split; [now exists 4|apply fibonacci_primitive_iff; lia].
      * split; [now exists 3|apply fibonacci_primitive_iff; lia].
    + apply Nat.eqb_neq in e12. destruct mem as [<-|[]].
      split; [apply Nat.divide_refl|apply fibonacci_primitive_iff; lia].
Qed.

Local Lemma rank_basis_down d x y (div : Nat.divide x y) (clean : Nat.gcd d y=1) :
  Nat.gcd d x=1.
Proof.
  apply Nat.divide_1_r. rewrite <-clean. apply Nat.gcd_greatest; [apply Nat.gcd_divide_l|].
  eapply Nat.divide_trans; [apply Nat.gcd_divide_r|exact div].
Qed.

Local Lemma rank_basis_mul d x y : Nat.gcd d (x*y)=1 <-> Nat.gcd d x=1 /\ Nat.gcd d y=1.
Proof.
  split.
  - intro h. split; eapply rank_basis_down; [apply Nat.divide_factor_l|exact h|apply Nat.divide_factor_r|exact h].
  - intros [hx hy]. set (g:=Nat.gcd d (x*y)).
    assert (gd : Nat.divide g d) by apply Nat.gcd_divide_l.
    assert (gx : Nat.gcd g x=1) by (rewrite Nat.gcd_comm; apply (rank_basis_down x g d gd); now rewrite Nat.gcd_comm).
    assert (gy : Nat.divide g y) by (apply (Nat.gauss g x y); [apply Nat.gcd_divide_r|exact gx]).
    apply Nat.divide_1_r. rewrite <-hy. now apply Nat.gcd_greatest.
Qed.

Theorem fib_rank_basis_coprime d h :
  Nat.gcd d (fib h)=1 <-> forall r, In r (fib_rank_basis h) -> Nat.gcd d (fib r)=1.
Proof.
  unfold fib_rank_basis. destruct (h=?1) eqn:e1; [apply Nat.eqb_eq in e1; subst h|].
  - replace (fib 1) with 1 by reflexivity. assert (z : Nat.gcd d 1=1) by (apply Nat.divide_1_r,Nat.gcd_divide_r). cbn. intuition.
  - destruct (h=?2) eqn:e2; cbn [orb].
    + apply Nat.eqb_eq in e2. subst h. replace (fib 2) with 1 by reflexivity.
      assert (z : Nat.gcd d 1=1) by (apply Nat.divide_1_r,Nat.gcd_divide_r). cbn. intuition.
    + destruct (h=?6) eqn:e6.
      * apply Nat.eqb_eq in e6. subst h.
        change (Nat.gcd d (2*(2*2))=1 <-> forall r, In r (3::nil) -> Nat.gcd d (fib r)=1).
        rewrite !rank_basis_mul. cbn [In]. split; [intros [? _] r [<-|[]]; assumption|intro all; specialize (all 3 (or_introl eq_refl)); change (Nat.gcd d 2=1) in all; tauto].
      * destruct (h=?12) eqn:e12.
        -- apply Nat.eqb_eq in e12. subst h.
           change (Nat.gcd d ((2*2)*(2*2)*(3*3))=1 <-> forall r, In r (3::4::nil) -> Nat.gcd d (fib r)=1).
           rewrite !rank_basis_mul. cbn [In]. split.
           ++ intros h r [<-|[<-|[]]]; change (Nat.gcd d 2=1) || change (Nat.gcd d 3=1); tauto.
           ++ intro all. pose proof (all 3 ltac:(auto)) as two. pose proof (all 4 ltac:(auto)) as three.
              change (Nat.gcd d 2=1) in two. change (Nat.gcd d 3=1) in three. tauto.
        -- cbn [In]. split; [intros eq r [<-|[]]; assumption|intro all; apply all; auto].
Qed.

Theorem sampled_sieve_rank_cut a n xs h (ha : 0<a) (hn : 0<n) (cx : prime_cuts n xs)
    (div : Nat.divide h (a*n)) (witness : exists p, term_prime p /\ first_zero_index p h) :
  Nat.gcd (sampled_sieve a n xs) (fib h)=1 <-> Nat.lcm a h<>a*n.
Proof.
  destruct witness as [p [pp first]]. pose proof (proj1 first) as hp.
  split.
  - intros clean eq. assert (sf : sampled_first p a n) by (apply (sampled_rank_lcm p h a n first ha); lia).
    pose proof (sampled_sieve_prime_powers a n xs ha hn cx p pp 0) as spec. rewrite Nat.pow_1_r in spec.
    assert (pd : Nat.divide p (sampled_sieve a n xs)) by (apply spec; split; [apply sf|exact sf]).
    pose proof (Nat.gcd_greatest _ _ _ pd (proj1 (proj2 first))) as z. rewrite clean in z.
    apply Nat.divide_1_r in z. destruct pp; lia.
  - intro ne. destruct (Nat.divide_lcm_l a h) as [k eq].
    assert (ld : Nat.divide (Nat.lcm a h) (a*n)) by (apply Nat.lcm_least; [apply Nat.divide_factor_l|exact div]).
    assert (kn : Nat.divide k n) by (apply (Nat.mul_divide_cancel_l k n a ltac:(lia)); now replace (a*k) with (Nat.lcm a h) by nia).
    assert (kp : 0<k) by (destruct k; [assert (z : Nat.lcm a h=0) by nia; apply Nat.lcm_eq_0 in z; lia|lia]).
    pose proof (Nat.divide_pos_le k n hn kn). assert (lt : k<n) by nia.
    destruct (proj1 (sampled_sieve_divisors a n xs ha hn cx _) (Nat.divide_refl _)) as [_ clean].
    apply (rank_basis_down _ _ (fib (a*k))); [apply fib_dvd_of_index; replace (a*k) with (Nat.lcm a h) by nia; apply Nat.divide_lcm_r|auto].
Qed.

Theorem sampled_sieve_coprime_test a n xs h (ha : 0<a) (hn : 0<n) (cx : prime_cuts n xs)
    (hh : 0<h) (div : Nat.divide h (a*n)) :
  Nat.gcd (sampled_sieve a n xs) (fib h)=1 <-> forall r, In r (fib_rank_basis h) -> Nat.lcm a r<>a*n.
Proof.
  rewrite fib_rank_basis_coprime. split; intros all r mem;
    destruct (fib_rank_basis_witnesses h r hh mem) as [rh wit];
    apply (sampled_sieve_rank_cut a n xs r ha hn cx (Nat.divide_trans _ _ _ rh div) wit); auto.
Qed.

Definition sampled_inclusion a n m :=
  forall q, term_prime q -> Nat.divide q m -> forall r, In r (fib_rank_basis (a*n/q)) -> Nat.lcm a r<>a*n.

Theorem sampled_sieve_dvd_test a b n m xs ys (ha : 0<a) (hb : 0<b) (hn : 0<n) (hm : 0<m)
    (cx : prime_cuts n xs) (cy : prime_cuts m ys) (target : a*n=b*m) :
  Nat.divide (sampled_sieve a n xs) (sampled_sieve b m ys) <-> sampled_inclusion a n m.
Proof.
  pose proof (proj1 (sampled_sieve_divisors a n xs ha hn cx _) (Nat.divide_refl _)) as [full _].
  rewrite (sampled_sieve_cofactors b m ys hb hm cy),<-target. unfold sampled_inclusion.
  assert (test : forall q, term_prime q -> Nat.divide q m ->
    (Nat.gcd (sampled_sieve a n xs) (fib (a*n/q))=1 <->
    forall r, In r (fib_rank_basis (a*n/q)) -> Nat.lcm a r<>a*n)).
  { intros q pp [k eq]. pose proof (proj1 pp) as pq.
    assert (fac : a*n=(b*k)*q) by nia. apply sampled_sieve_coprime_test; try assumption;
      rewrite fac, Nat.div_mul by lia; [nia|apply Nat.divide_factor_l]. }
  split.
  - intros [_ clean] q pp qm. exact (proj1 (test q pp qm) (clean q pp qm)).
  - intro all. split; [exact full|]. intros q pp qm. exact (proj2 (test q pp qm) (all q pp qm)).
Qed.

Theorem sampled_sieve_eq_test a b n m xs ys (ha : 0<a) (hb : 0<b) (hn : 0<n) (hm : 0<m)
    (cx : prime_cuts n xs) (cy : prime_cuts m ys) (target : a*n=b*m) :
  sampled_sieve a n xs=sampled_sieve b m ys <-> sampled_inclusion a n m /\ sampled_inclusion b m n.
Proof.
  rewrite <-(sampled_sieve_dvd_test a b n m xs ys ha hb hn hm cx cy target),
    <-(sampled_sieve_dvd_test b a m n ys xs hb ha hm hn cy cx (eq_sym target)).
  split; [intros ->; split; apply Nat.divide_refl|intros [ab ba]; now apply Nat.divide_antisym].
Qed.

Theorem lcm_prime_cofactor_eq a n q (ha:0<a) (hn:0<n) (pq:term_prime q)
    (qd:Nat.divide q (a*n)) :
    Nat.lcm a (a*n/q) = a*n <-> ~ Nat.divide q n.
Proof.
  destruct pq as [qp prime]. destruct qd as [c hc].
  assert (cp:0<c) by nia.
  assert (fac:a*n/q=c) by (rewrite hc; apply Nat.div_mul; lia).
  rewrite fac.
  assert (ac : Nat.divide a c <-> Nat.divide q n).
  { split; intros [k eq]; exists k; nia. }
  destruct (Nat.divide_lcm_r a c) as [t ht].
  assert (ld : Nat.divide (Nat.lcm a c) (a*n)).
  { apply Nat.lcm_least; [apply Nat.divide_factor_l | rewrite hc; apply Nat.divide_factor_l]. }
  assert (td : Nat.divide t q).
  { destruct ld as [k hk]. exists k. nia. }
  split.
  - intros eq qn. apply ac in qn.
    assert (small : Nat.lcm a c = c).
    { apply Nat.divide_antisym; [now apply Nat.lcm_least | apply Nat.divide_lcm_r]. }
    nia.
  - intros h. destruct (prime t td) as [one | same]; [exfalso; apply h, ac | nia].
    pose proof (Nat.divide_lcm_l a c). now replace c with (Nat.lcm a c) by nia.
Qed.
Theorem sampled_sieve_regular_dvd a b n m xs ys (ha:0<a) (hb:0<b) (hn:0<n) (hm:0<m)
    (cx:prime_cuts n xs) (cy:prime_cuts m ys) (target:a*n=b*m)
    (regular:forall q, term_prime q -> Nat.divide q m ->
      a*n/q<>1 /\ a*n/q<>2 /\ a*n/q<>6 /\ a*n/q<>12) :
    Nat.divide (sampled_sieve a n xs) (sampled_sieve b m ys) <->
      forall q, term_prime q -> Nat.divide q m -> Nat.divide q n.
Proof.
  rewrite (sampled_sieve_dvd_test a b n m xs ys ha hb hn hm cx cy target).
  assert (test : forall q, term_prime q -> Nat.divide q m ->
     (forall r, In r (fib_rank_basis (a*n/q)) -> Nat.lcm a r<>a*n) <-> Nat.divide q n).
  { intros q pq qm. destruct (regular q pq qm) as [h1 [h2 [h6 h12]]].
    assert (qt:Nat.divide q (a*n)) by (rewrite target; now apply Nat.divide_mul_r).
    unfold fib_rank_basis. apply Nat.eqb_neq in h1,h2,h6,h12.
    rewrite h1,h2,h6,h12; simpl.
    pose proof (lcm_prime_cofactor_eq a n q ha hn pq qt) as eq.
    split.
    - intros clean. destruct (Nat.eq_dec (n mod q) 0) as [z|nz].
      + apply Nat.Lcm0.mod_divide; exact z.
      + exfalso. apply (clean (a*n/q)); [now left|]. apply eq.
        intro d. apply nz,Nat.Lcm0.mod_divide; exact d.
    - intros d r [same|bad]; [subst r|contradiction].
      intro equal. exact ((proj1 eq equal) d). }
  unfold sampled_inclusion; split; intros h q p d.
  - exact (proj1 (test q p d) (h q p d)).
  - exact (proj2 (test q p d) (h q p d)).
Qed.

Theorem sampled_sieve_regular_eq a b n m xs ys (ha:0<a) (hb:0<b) (hn:0<n) (hm:0<m)
    (cx:prime_cuts n xs) (cy:prime_cuts m ys) (target:a*n=b*m)
    (regular:forall q, term_prime q -> Nat.divide q (a*n) ->
      a*n/q<>1 /\ a*n/q<>2 /\ a*n/q<>6 /\ a*n/q<>12) :
    sampled_sieve a n xs=sampled_sieve b m ys <->
      forall q, term_prime q -> (Nat.divide q n <-> Nat.divide q m).
Proof.
  split; [intro eq|now apply sampled_sieve_same_support].
  assert (left:Nat.divide (sampled_sieve a n xs) (sampled_sieve b m ys)) by (rewrite eq; apply Nat.divide_refl).
  assert (right:Nat.divide (sampled_sieve b m ys) (sampled_sieve a n xs)) by (rewrite eq; apply Nat.divide_refl).
  assert (lr:forall q, term_prime q -> Nat.divide q m ->
    a*n/q<>1 /\ a*n/q<>2 /\ a*n/q<>6 /\ a*n/q<>12).
  { intros q pr d. apply regular; [exact pr|rewrite target; now apply Nat.divide_mul_r]. }
  assert (rr:forall q, term_prime q -> Nat.divide q n ->
    b*m/q<>1 /\ b*m/q<>2 /\ b*m/q<>6 /\ b*m/q<>12).
  { intros q pr d. rewrite <-target. apply regular; [exact pr|now apply Nat.divide_mul_r]. }
  intros q pq; split.
  - exact (proj1 (sampled_sieve_regular_dvd b a m n ys xs hb ha hm hn cy cx (eq_sym target) rr) right q pq).
  - exact (proj1 (sampled_sieve_regular_dvd a b n m xs ys ha hb hn hm cx cy target lr) left q pq).
Qed.

Theorem lcm_complement_product a n r t (hn:0<n) (ht:0<t) (same:a*n=r*t) :
  Nat.lcm a r * Nat.gcd t n = a*n.
Proof.
  assert (scaled : (n*t)*Nat.lcm a r = (a*n)*Nat.lcm t n).
  { rewrite <-!Nat.lcm_mul_mono_l. f_equal; nia. }
  assert (prod : Nat.gcd t n * Nat.lcm t n = t*n).
  { unfold Nat.lcm. set (g:=Nat.gcd t n).
    assert (nz:g<>0) by (unfold g; rewrite Nat.gcd_eq_0; lia).
    destruct (Nat.gcd_divide_r t n) as [k eq]. change (n=k*g) in eq.
    rewrite eq,Nat.div_mul by exact nz. ring. }
  apply (Nat.mul_cancel_l _ _ (n*t) ltac:(nia)).
  replace (n*t*(Nat.lcm a r*Nat.gcd t n)) with ((n*t*Nat.lcm a r)*Nat.gcd t n) by ring.
  rewrite scaled. nia.
Qed.

Theorem lcm_complement_full a n r t (ha:0<a) (hn:0<n) (ht:0<t) (same:a*n=r*t) :
  Nat.lcm a r = a*n <-> Nat.gcd n t=1.
Proof.
  pose proof (lcm_complement_product a n r t hn ht same) as product.
  rewrite Nat.gcd_comm. split; intro h; rewrite h in product; nia.
Qed.

Definition cut_covered n q h := Nat.divide q n \/ h=1 \/ h=2 \/
  (h=6 /\ Nat.divide 2 n) \/ (h=12 /\ Nat.divide 2 n /\ Nat.divide 3 n).

Local Lemma cut_prime_unit n q (pr:term_prime q) : Nat.gcd n q=1 <-> ~Nat.divide q n.
Proof.
 split; [intros unit d|apply totient_prime_unit; exact pr].
 assert (g:Nat.gcd n q=q) by (apply Nat.divide_antisym; [apply Nat.gcd_divide_r|apply Nat.gcd_greatest; auto using Nat.divide_refl]).
 destruct pr. lia.
Qed.

Theorem sampled_cut_covered_iff a n h q (ha:0<a) (hn:0<n) (pr:term_prime q) (same:a*n=h*q) :
  (forall r, In r (fib_rank_basis h) -> Nat.lcm a r <> a*n) <-> cut_covered n q h.
Proof.
  assert (two:term_prime 2) by (apply prime_by_remainders; [lia|reflexivity]).
  assert (three:term_prime 3) by (apply prime_by_remainders; [lia|reflexivity]).
  pose proof (proj1 pr) as qp.
  assert (dec:forall d, Nat.divide d n \/ ~Nat.divide d n).
  { intro d. rewrite <-Nat.Lcm0.mod_divide. apply Nat.eq_decidable. }
  unfold fib_rank_basis,cut_covered.
  destruct (Nat.eqb_spec h 1); [subst h; simpl; tauto|].
  destruct (Nat.eqb_spec h 2); [subst h; simpl; tauto|].
  destruct (Nat.eqb_spec h 6).
  - subst h. cbn [orb].
    assert (rank:Nat.lcm a 3=a*n <-> Nat.gcd n (2*q)=1)
      by (apply lcm_complement_full; nia).
    rewrite rank_basis_mul, (cut_prime_unit n 2 two), (cut_prime_unit n q pr) in rank.
    assert (test:(forall r, In r (3::nil) -> Nat.lcm a r<>a*n) <-> Nat.lcm a 3<>a*n)
      by (cbn [In]; split; [intro all; apply all; now left|intros clean r [<-|[]]; exact clean]).
    rewrite test. destruct (dec 2),(dec q); intuition congruence.
  - destruct (Nat.eqb_spec h 12).
    + subst h. cbn [orb].
      assert (r3:Nat.lcm a 3=a*n <-> Nat.gcd n (2*(2*q))=1) by (apply lcm_complement_full; nia).
      assert (r4:Nat.lcm a 4=a*n <-> Nat.gcd n (3*q)=1) by (apply lcm_complement_full; nia).
      rewrite !rank_basis_mul,(cut_prime_unit n 2 two),(cut_prime_unit n q pr) in r3.
      rewrite rank_basis_mul,(cut_prime_unit n 3 three),(cut_prime_unit n q pr) in r4.
      assert (test:(forall r, In r (3::4::nil) -> Nat.lcm a r<>a*n) <-> Nat.lcm a 3<>a*n /\ Nat.lcm a 4<>a*n)
        by (cbn [In]; split; [intro all; split; apply all; auto|intros [x y] r [<-|[<-|[]]]; assumption]).
      rewrite test. destruct (dec 2),(dec 3),(dec q); intuition congruence.
    + cbn [orb].
      assert (rank:Nat.lcm a h=a*n <-> Nat.gcd n q=1) by (apply lcm_complement_full; nia).
      rewrite (cut_prime_unit n q pr) in rank.
      assert (test:(forall r, In r (h::nil) -> Nat.lcm a r<>a*n) <-> Nat.lcm a h<>a*n)
        by (cbn [In]; split; [intro all; apply all; now left|intros clean r [<-|[]]; exact clean]).
      rewrite test. destruct (dec q); tauto.
Qed.

Theorem sampled_sieve_complete_dvd a b n m xs ys (ha:0<a) (hb:0<b) (hn:0<n) (hm:0<m)
  (cx:prime_cuts n xs) (cy:prime_cuts m ys) (target:a*n=b*m) :
  Nat.divide (sampled_sieve a n xs) (sampled_sieve b m ys) <->
    forall q, term_prime q -> Nat.divide q m -> cut_covered n q (a*n/q).
Proof.
  rewrite (sampled_sieve_dvd_test a b n m xs ys ha hb hn hm cx cy target).
  assert (factor:forall q, term_prime q -> Nat.divide q m -> a*n=(a*n/q)*q).
  { intros q pq [k eq]. pose proof (proj1 pq).
    replace (a*n) with ((b*k)*q) by nia. now rewrite Nat.div_mul by lia. }
  unfold sampled_inclusion. split; intros all q pr qm.
  - exact (proj1 (sampled_cut_covered_iff a n (a*n/q) q ha hn pr (factor q pr qm)) (all q pr qm)).
  - exact (proj2 (sampled_cut_covered_iff a n (a*n/q) q ha hn pr (factor q pr qm)) (all q pr qm)).
Qed.

Theorem sampled_sieve_complete_eq a b n m xs ys (ha:0<a) (hb:0<b) (hn:0<n) (hm:0<m)
  (cx:prime_cuts n xs) (cy:prime_cuts m ys) (target:a*n=b*m) :
  sampled_sieve a n xs=sampled_sieve b m ys <->
    (forall q, term_prime q -> Nat.divide q m -> cut_covered n q (a*n/q)) /\
    (forall q, term_prime q -> Nat.divide q n -> cut_covered m q (b*m/q)).
Proof.
  rewrite <-(sampled_sieve_complete_dvd a b n m xs ys ha hb hn hm cx cy target),
    <-(sampled_sieve_complete_dvd b a m n ys xs hb ha hm hn cy cx (eq_sym target)).
  split; [intros ->; split; apply Nat.divide_refl|intros [ab ba]; now apply Nat.divide_antisym].
Qed.

Theorem exceptional_cut_unique p q N (pp:term_prime p) (pq:term_prime q)
    (left:N=p \/ N=2*p \/ N=6*p \/ N=12*p)
    (right:N=q \/ N=2*q \/ N=6*q \/ N=12*q) : p=q.
Proof.
  assert (chain:Nat.divide p q \/ Nat.divide q p).
  { destruct left as [H|[H|[H|H]]], right as [K|[K|[K|K]]];
    first [left; exists 1; lia |
           left; first [solve [exists 2; lia] | solve [exists 3; lia] | solve [exists 6; lia] | solve [exists 12; lia]] |
           right; first [solve [exists 2; lia] | solve [exists 3; lia] | solve [exists 6; lia] | solve [exists 12; lia]]]. }
  destruct pp as [hp dp], pq as [hq dq], chain as [d|d]; [specialize (dq p d)|specialize (dp q d)]; lia.
Qed.

Theorem sampled_cut_coprime a n xs h q (ha:0<a) (hn:0<n) (cx:prime_cuts n xs)
    (pq:term_prime q) (same:a*n=h*q) : cut_covered n q h <-> Nat.gcd (sampled_sieve a n xs) (fib h)=1.
Proof.
  assert (hh:0<h) by nia.
  assert (dv:Nat.divide h (a*n)) by (exists q; nia).
  rewrite <-(sampled_cut_covered_iff a n h q ha hn pq same), (sampled_sieve_coprime_test a n xs h ha hn cx hh dv). reflexivity.
Qed.

Theorem sampled_sieve_signature_eq a b n m xs ys (ha:0<a) (hb:0<b) (hn:0<n) (hm:0<m)
    (cx:prime_cuts n xs) (cy:prime_cuts m ys) (target:a*n=b*m) :
  sampled_sieve a n xs=sampled_sieve b m ys <-> forall q, term_prime q -> Nat.divide q (a*n) ->
    (cut_covered n q (a*n/q) <-> cut_covered m q (a*n/q)).
Proof.
  split.
  - intros eq q pr [k hk]. assert (fact:a*n=(a*n/q)*q) by (rewrite hk, Nat.div_mul; [reflexivity|destruct pr; lia]).
    rewrite (sampled_cut_coprime a n xs _ q ha hn cx pr fact), (sampled_cut_coprime b m ys _ q hb hm cy pr (eq_trans (eq_sym target) fact)), eq. reflexivity.
  - intro sig. apply (proj2 (sampled_sieve_complete_eq a b n m xs ys ha hb hn hm cx cy target)).
    split; intros q pr d.
    + assert (dt:Nat.divide q (a*n)) by (rewrite target; apply Nat.divide_mul_r; exact d).
      apply (proj2 (sig q pr dt)). now left.
    + assert (dt:Nat.divide q (a*n)) by (apply Nat.divide_mul_r; exact d).
      rewrite <-target. apply (proj1 (sig q pr dt)). now left.
Qed.

Fixpoint sampled_signatures (flags:list bool) (missed:bool) : list (list bool) :=
  match flags with
  | nil => if missed then (false::nil)::(true::nil)::nil else (true::nil)::nil
  | flag::rest => map (cons false) (sampled_signatures rest (orb missed flag)) ++
                  map (cons true) (sampled_signatures rest missed)
  end.

Theorem sampled_signature_count flags :
  length (sampled_signatures flags true)=2*2^length flags /\
  length (sampled_signatures flags false)+2^length (filter negb flags)=2*2^length flags.
Proof.
  induction flags as [|flag flags [full forced]]; [split; reflexivity|].
  destruct flag; cbn [sampled_signatures filter negb orb length]; rewrite !length_app, !length_map; cbn [Nat.pow]; lia.
Qed.

Theorem sampled_sieve_one_cut_eq a b n m xs ys q (ha:0<a) (hb:0<b) (hn:0<n) (hm:0<m)
    (cx:prime_cuts n xs) (cy:prime_cuts m ys) (target:a*n=b*m) (pq:term_prime q)
    (exc:a*n=q \/ a*n=2*q \/ a*n=6*q \/ a*n=12*q) :
  sampled_sieve a n xs=sampled_sieve b m ys <->
    (cut_covered n q (a*n/q) <-> cut_covered m q (a*n/q)) /\
    forall p, term_prime p -> Nat.divide p (a*n) -> p<>q -> (Nat.divide p n <-> Nat.divide p m).
Proof.
  assert (dq:Nat.divide q (a*n)) by (destruct exc as [H|[H|[H|H]]]; rewrite H; auto using Nat.divide_refl, Nat.divide_mul_r).
  assert (ordinary:forall p, term_prime p -> Nat.divide p (a*n) -> p<>q -> forall u,
      cut_covered u p (a*n/p) <-> Nat.divide p u).
  { intros p pp [k hk] ne u. assert (pr:0<p) by (destruct pp; lia).
    assert (fact:a*n=(a*n/p)*p) by (rewrite hk,Nat.div_mul by lia; reflexivity).
    assert (reg:~(a*n/p=1 \/ a*n/p=2 \/ a*n/p=6 \/ a*n/p=12)).
    { intro bad. apply ne. apply (exceptional_cut_unique p q (a*n) pp pq); [|exact exc].
      destruct bad as [h|[h|[h|h]]]; rewrite h in fact; lia. }
    unfold cut_covered. tauto. }
  rewrite (sampled_sieve_signature_eq a b n m xs ys ha hb hn hm cx cy target).
  split; [intro all; split; [apply all; assumption|]|intros [special rest] p pp d].
  - intros p pp d ne. rewrite <-(ordinary p pp d ne n), <-(ordinary p pp d ne m). now apply all.
  - destruct (Nat.eq_dec p q) as [->|ne]; [exact special|].
    rewrite (ordinary p pp d ne n), (ordinary p pp d ne m). now apply rest.
Qed.

Fixpoint stride_unrank (rs:list nat) (i:nat) : list nat :=
  match rs with nil => nil | r::rest => i mod r :: stride_unrank rest (i/r) end.
Fixpoint stride_rank (rs ds:list nat) : nat :=
  match rs,ds with r::rest,d::tail => d+r*stride_rank rest tail | _,_ => 0 end.
Fixpoint stride_digits (rs ds:list nat) : Prop :=
  match rs,ds with nil,nil => True | r::rest,d::tail => d<r /\ stride_digits rest tail | _,_ => False end.

Theorem stride_rank_unrank rs i (bound:i<fold_right Nat.mul 1 rs) :
  stride_digits rs (stride_unrank rs i) /\ stride_rank rs (stride_unrank rs i)=i.
Proof.
  revert i bound. induction rs as [|r rs ih]; intros i bound; cbn [fold_right] in bound.
  - cbn. lia.
  - assert (pos:0<r) by nia.
    assert (tail:i/r<fold_right Nat.mul 1 rs) by (apply Nat.Div0.div_lt_upper_bound; nia).
    destruct (ih _ tail) as [valid inv]. cbn [stride_unrank stride_digits stride_rank].
    rewrite inv. pose proof (Nat.div_mod i r ltac:(lia)). pose proof (Nat.mod_upper_bound i r ltac:(lia)). intuition lia.
Qed.

Theorem stride_unrank_rank rs ds (valid:stride_digits rs ds) :
  stride_rank rs ds<fold_right Nat.mul 1 rs /\ stride_unrank rs (stride_rank rs ds)=ds.
Proof.
  revert ds valid. induction rs as [|r rs ih]; intros [|d ds] valid; cbn [stride_digits] in valid; try contradiction.
  - split; [exact (Nat.lt_0_succ 0)|reflexivity].
  - destruct valid as [small tail]. destruct (ih ds tail) as [bound inv].
    cbn [stride_rank stride_unrank fold_right].
    set (j:=stride_rank rs ds) in *.
    replace (d+r*j) with (d+j*r) by ring.
    rewrite Nat.Div0.mod_add, Nat.div_add by lia.
    rewrite Nat.mod_small, Nat.div_small by lia. cbn [Nat.add]. rewrite inv. split; [nia|reflexivity].
Qed.

From Stdlib Require Import btauto.Btauto.

Local Lemma stride_iff_bit (x y:bool) : (x=true <-> y=true) <-> negb (xorb x y)=true.
Proof. destruct x,y; cbn; intuition discriminate. Qed.
Local Lemma stride_imp_bit (x y:bool) : (x=true -> y=true) <-> orb (negb x) y=true.
Proof. destruct x,y; cbn; intuition discriminate. Qed.
Local Lemma stride_not_bit (x:bool) : (~(x=true)) <-> negb x=true.
Proof. destruct x; cbn; intuition discriminate. Qed.

Theorem cut_class_flexible n m q h
    (two:q<>2 -> (Nat.divide 2 n <-> Nat.divide 2 m)) (three:q<>3 -> (Nat.divide 3 n <-> Nat.divide 3 m)) :
  (cut_covered n q h <-> cut_covered m q h) <->
    ((Nat.divide q n <-> Nat.divide q m) \/ h=1 \/ h=2 \/ (h=6 /\ q<>2 /\ Nat.divide 2 n) \/
     (h=12 /\ q<>2 /\ q<>3 /\ Nat.divide 2 n /\ Nat.divide 3 n)).
Proof.
  destruct (Nat.eq_dec q 2) as [->|ne2]; [|destruct (Nat.eq_dec q 3) as [->|ne3]].
  all: revert two three; try revert ne2; try revert ne3; unfold cut_covered.
  all: setoid_rewrite <-Nat.Lcm0.mod_divide; setoid_rewrite <-Nat.eqb_eq.
  all: repeat first [progress setoid_rewrite stride_not_bit | progress setoid_rewrite <-Bool.andb_true_iff |
    progress setoid_rewrite <-Bool.orb_true_iff | progress setoid_rewrite stride_iff_bit | progress setoid_rewrite stride_imp_bit].
  all: cbn [Nat.eqb]; btauto.
Qed.

Fixpoint stride_box (axes:list (nat*nat)) : list (list nat) :=
  match axes with nil => nil::nil | (lo,width)::rest =>
    flat_map (fun d => map (cons (lo+d)) (stride_box rest)) (List.seq 0 width) end.

Theorem stride_box_count axes : length (stride_box axes)=fold_right Nat.mul 1 (map (@snd nat nat) axes).
Proof.
  induction axes as [|[lo w] axes ih]; [reflexivity|]. cbn [stride_box map snd fold_right].
  generalize (List.seq 0 w) (length_seq w 0). intros digits size. rewrite <-size, <-ih. clear size.
  induction digits as [|d digits step]; [reflexivity|].
  cbn [flat_map length Nat.mul]. rewrite length_app, length_map. now rewrite step.
Qed.

Fixpoint stride_weights (axes:list (bool*nat)) (e:nat) (missed:bool) : list nat :=
  match axes with
  | nil => if missed then 1::e::nil else (1+e)::nil
  | (required,c)::rest => stride_weights rest e (orb missed required) ++ map (Nat.mul c) (stride_weights rest e missed)
  end.
Fixpoint stride_moment (k:nat) (ws:list nat) : nat :=
  match ws with nil => 0 | w::rest => w^k + stride_moment k rest end.
Fixpoint stride_ordinary_mass (k:nat) (axes:list (bool*nat)) : nat :=
  match axes with nil => 1 | (_,c)::rest => (1+c^k)*stride_ordinary_mass k rest end.
Fixpoint stride_required_mass (k:nat) (axes:list (bool*nat)) : nat :=
  match axes with nil => 1 | (req,c)::rest => (if req then c^k else 1+c^k)*stride_required_mass k rest end.

Theorem stride_moment_join k c xs ys :
  stride_moment k (xs ++ map (Nat.mul c) ys)=stride_moment k xs+c^k*stride_moment k ys.
Proof.
  assert (scale:stride_moment k (map (Nat.mul c) ys)=c^k*stride_moment k ys).
  { induction ys; cbn [map stride_moment]; [ring|rewrite IHys,Nat.pow_mul_l; ring]. }
  induction xs; cbn [app stride_moment]; [exact scale|rewrite IHxs; ring].
Qed.

Theorem stride_class_moments axes e k :
  stride_moment k (stride_weights axes e true)=(1+e^k)*stride_ordinary_mass k axes /\
  stride_moment k (stride_weights axes e false)+(1+e^k)*stride_required_mass k axes=
    (1+e^k)*stride_ordinary_mass k axes+(1+e)^k*stride_required_mass k axes.
Proof.
  induction axes as [|[req c] axes [full forced]].
  - cbn [stride_weights stride_moment stride_ordinary_mass stride_required_mass]. rewrite Nat.pow_1_l. split; ring.
  - pose proof (f_equal (Nat.mul (c^k)) forced) as scaled.
    destruct req; cbn [stride_weights stride_ordinary_mass stride_required_mass orb]; rewrite !stride_moment_join, full; split; nia.
Qed.

Theorem stride_pair_collisions axes e : stride_moment 2 (stride_weights axes e false)=
  (1+e^2)*stride_ordinary_mass 2 axes+2*e*stride_required_mass 2 axes.
Proof.
  pose proof (proj2 (stride_class_moments axes e 2)) as balance.
  replace ((1+e)^2*stride_required_mass 2 axes) with
    ((1+e^2)*stride_required_mass 2 axes + 2*e*stride_required_mass 2 axes) in balance by (cbn [Nat.pow]; ring). lia.
Qed.

Fixpoint stride_layouts (axes:list (bool*nat)) (e:nat) (missed:bool) : list (list (nat*nat)) :=
  match axes with
  | nil => if missed then ((0,1)::nil)::((1,e)::nil)::nil else ((0,1+e)::nil)::nil
  | (req,c)::rest => map (cons (0,1)) (stride_layouts rest e (orb missed req)) ++
                       map (cons (1,c)) (stride_layouts rest e missed)
  end.

Theorem stride_weights_box_sizes axes e missed :
  map (fun box => length (stride_box box)) (stride_layouts axes e missed) = stride_weights axes e missed.
Proof.
  assert (prefix:forall lo w boxes, map (fun box => length (stride_box box)) (map (cons (lo,w)) boxes) =
    map (Nat.mul w) (map (fun box => length (stride_box box)) boxes)).
  { intros lo w boxes. induction boxes; [reflexivity|]. cbn [map].
    rewrite !stride_box_count. cbn [map snd fold_right]. now rewrite IHboxes. }
  revert missed. induction axes as [|[req c] rest ih]; intro missed.
  - destruct missed; cbn [stride_layouts stride_weights map]; rewrite !stride_box_count; cbn [map fold_right snd]; f_equal; try ring; now rewrite !Nat.mul_1_r.
  - cbn [stride_weights stride_layouts]. rewrite map_app, !prefix, !ih.
    f_equal. induction (stride_weights rest e (orb missed req)); [reflexivity|]. cbn [map]. now rewrite Nat.mul_1_l, IHl.
Qed.

Theorem stride_distinct_pairs ws : fold_right Nat.add 0 (map (fun w => w*(w-1)) ws)+stride_moment 1 ws=stride_moment 2 ws.
Proof.
  induction ws as [|w ws ih]; [reflexivity|]. cbn [map fold_right stride_moment].
  assert (local_count:w*(w-1)+w=w^2) by (destruct w; cbn [Nat.sub Nat.pow]; nia).
  rewrite Nat.pow_1_r. lia.
Qed.

Fixpoint inverse_marker N d (ps:list nat) :=
  match ps with nil => 1 | p::rest => if Nat.gcd d (fib (N/p)) =? 1 then inverse_marker N d rest else p*inverse_marker N d rest end.
Definition inverse_position N d ps := strip_common N N (inverse_marker N d ps).
Definition inverse_stride N d ps := N/inverse_position N d ps.

Theorem inverse_marker_prime N d q ps (pq:term_prime q) (primes:forall p, In p ps -> term_prime p) :
  Nat.divide q (inverse_marker N d ps) <-> In q ps /\ Nat.gcd d (fib (N/q))<>1.
Proof.
  induction ps as [|p ps ih].
  - cbn [inverse_marker In]. pose proof (proj1 pq). split; [intro hit; apply Nat.divide_1_r in hit; lia|tauto].
  - assert (pp:term_prime p) by (apply primes; now left).
    specialize (ih ltac:(intros r h; apply primes; now right)). cbn [inverse_marker In].
    destruct (Nat.eqb_spec (Nat.gcd d (fib (N/p))) 1) as [clean|bad].
    + rewrite ih. intuition congruence.
    + destruct (Nat.eq_dec q p) as [->|ne].
      * split; [intro; tauto|intro; apply Nat.divide_factor_l].
      * assert (miss:~Nat.divide q p) by (intro v; destruct (proj2 pp q v); [destruct pq; lia|congruence]).
        assert (cop:Nat.gcd q p=1) by (rewrite Nat.gcd_comm; now apply totient_prime_unit).
        split; [intro v; pose proof (Nat.gauss q p _ v cop) as rest; tauto|intros [[eq|h] hbad]; [congruence|apply Nat.divide_mul_r; now apply ih]].
Qed.

Theorem sampled_sieve_inverse_position a n d xs ps (ha:0<a) (hn:0<n) (cx:prime_cuts n xs)
    (catalog:forall q, In q ps <-> term_prime q /\ Nat.divide q (a*n)) :
  Nat.divide d (sampled_sieve a n xs) <-> Nat.divide d (fib (a*n)) /\ Nat.divide n (inverse_position (a*n) d ps).
Proof.
  rewrite (sampled_sieve_cofactors a n xs ha hn cx d). unfold inverse_position. rewrite strip_common_spec by nia.
  assert (div:Nat.divide n (a*n)) by apply Nat.divide_factor_r.
  set (g:=inverse_marker (a*n) d ps).
  assert (mark:forall q, term_prime q -> Nat.divide q n -> (Nat.divide q g <-> Nat.gcd d (fib (a*n/q))<>1)).
  { intros q pq qn. unfold g. rewrite inverse_marker_prime by (auto; intros r mem; exact (proj1 (proj1 (catalog r) mem))).
    assert (In q ps) by (apply catalog; split; [exact pq|now apply Nat.divide_mul_r]). tauto. }
  assert (test:(forall q, term_prime q -> Nat.divide q n -> Nat.gcd d (fib (a*n/q))=1) <-> Nat.gcd n g=1).
  { split.
    - intro clean. destruct (Nat.eq_dec (Nat.gcd n g) 1); auto.
      assert (nz:Nat.gcd n g<>0) by (rewrite Nat.gcd_eq_0; lia).
      destruct (term_has_prime (Nat.gcd n g) ltac:(lia)) as [q [pq hit]].
      pose proof (Nat.divide_trans _ _ _ hit (Nat.gcd_divide_l n g)) as qn.
      pose proof (Nat.divide_trans _ _ _ hit (Nat.gcd_divide_r n g)) as qg.
      exact (False_ind _ ((proj1 (mark q pq qn) qg) (clean q pq qn))).
    - intros unit q pq qn. destruct (Nat.eq_dec (Nat.gcd d (fib (a*n/q))) 1) as [clean|bad]; auto.
      pose proof (Nat.gcd_greatest n g q qn (proj2 (mark q pq qn) bad)) as hit.
      rewrite unit in hit; apply Nat.divide_1_r in hit. destruct pq; lia. }
  tauto.
Qed.

Theorem inverse_stride_factorization N d ps (pos:0<N) : 0<inverse_position N d ps /\ 0<inverse_stride N d ps /\
  inverse_stride N d ps*inverse_position N d ps=N.
Proof.
  set (m:=inverse_position N d ps). assert (div:Nat.divide m N).
  { apply (proj1 (proj1 (strip_common_spec N N (inverse_marker N d ps) m pos ltac:(lia)) (Nat.divide_refl m))). }
  destruct div as [b H]. assert (nz:m<>0) by nia. unfold inverse_stride; fold m. rewrite H,Nat.div_mul by exact nz. nia.
Qed.

Theorem complementary_stride_dvd a n b m (hb:0<b) (hn:0<n) (same:a*n=b*m) : Nat.divide n m <-> Nat.divide b a.
Proof. split; intros [k hk]; exists k; nia. Qed.

Theorem sampled_sieve_inverse_stride a n d xs ps (ha:0<a) (hn:0<n) (cx:prime_cuts n xs)
    (catalog:forall q, In q ps <-> term_prime q /\ Nat.divide q (a*n)) :
  Nat.divide d (sampled_sieve a n xs) <-> Nat.divide d (fib (a*n)) /\ Nat.divide (inverse_stride (a*n) d ps) a.
Proof.
  destruct (inverse_stride_factorization (a*n) d ps ltac:(nia)) as [hm [hb fac]].
  rewrite (sampled_sieve_inverse_position a n d xs ps ha hn cx catalog), (complementary_stride_dvd a n _ _ hb hn (eq_sym fac)). reflexivity.
Qed.

Theorem sampled_sieve_stride_monotone a n b m xs ys (ha:0<a) (hn:0<n) (hb:0<b) (hm:0<m)
    (cx:prime_cuts n xs) (cy:prime_cuts m ys) (same:a*n=b*m) (div:Nat.divide b a) :
  Nat.divide (sampled_sieve b m ys) (sampled_sieve a n xs).
Proof.
  pose proof (proj2 (complementary_stride_dvd a n b m hb hn same) div) as nm.
  destruct (proj1 (sampled_sieve_cofactors b m ys hb hm cy _) (Nat.divide_refl _)) as [full clean].
  apply (proj2 (sampled_sieve_cofactors a n xs ha hn cx _)). rewrite same. split; [exact full|].
  intros q pq qn. apply clean; [exact pq|eapply Nat.divide_trans; eassumption].
Qed.

Theorem sampled_sieve_inverse_image N d ps ys (pos:0<N) (catalog:forall q, In q ps <-> term_prime q /\ Nat.divide q N)
    (cy:prime_cuts (inverse_position N d ps) ys) :
  (exists a n xs, 0<a /\ 0<n /\ a*n=N /\ prime_cuts n xs /\ sampled_sieve a n xs=d) <->
  sampled_sieve (inverse_stride N d ps) (inverse_position N d ps) ys=d.
Proof.
  set (b:=inverse_stride N d ps). set (m:=inverse_position N d ps) in *.
  destruct (inverse_stride_factorization N d ps pos) as [hm [hb fac]]. fold b m in hm,hb,fac.
  split.
  - intros (a & n & xs & ha & hn & same & cx & hit).
    pose proof (sampled_sieve_inverse_stride a n d xs ps ha hn cx ltac:(rewrite same; exact catalog)) as query.
    rewrite same,hit in query. destruct (proj1 query (Nat.divide_refl d)) as [full need].
    apply Nat.divide_antisym.
    + rewrite <-hit. apply sampled_sieve_stride_monotone; auto. congruence.
    + pose proof (sampled_sieve_inverse_stride b m d ys ps hb hm cy ltac:(rewrite fac; exact catalog)) as base.
      rewrite fac in base. apply base. split; [exact full|apply Nat.divide_refl].
  - intro hit. exists b,m,ys. auto.
Qed.

Fixpoint inverse_batch (N:nat) (ps ds:list nat) : nat :=
  match ds with nil => 1 | d::tail => Nat.lcm (inverse_stride N d ps) (inverse_batch N ps tail) end.

Definition mixed_stride_test N ps required forbidden s :=
  (forall d, In d required -> Nat.divide d (fib N)) /\ Nat.divide (inverse_batch N ps required) s /\
  (forall d, In d forbidden -> Nat.divide d (fib N) -> ~Nat.divide (inverse_stride N d ps) s).

Theorem inverse_batch_dvd N s ps ds :
  Nat.divide (inverse_batch N ps ds) s <-> forall d, In d ds -> Nat.divide (inverse_stride N d ps) s.
Proof.
  induction ds as [|d ds IH]; simpl.
  - split; [tauto|intros; apply Nat.divide_1_l].
  - split.
    + intros H x [<-|h].
      * eapply Nat.divide_trans; [apply Nat.divide_lcm_l|exact H].
      * apply IH; [eapply Nat.divide_trans; [apply Nat.divide_lcm_r|exact H]|exact h].
    + intros all. apply Nat.lcm_least; [apply all; auto|apply IH; intros; apply all; auto].
Qed.

Theorem inverse_batch_target N ps ds (pos:0<N) : Nat.divide (inverse_batch N ps ds) N.
Proof.
  apply inverse_batch_dvd. intros d _.
  destruct (inverse_stride_factorization N d ps pos) as [_ [_ fac]].
  exists (inverse_position N d ps). nia.
Qed.

Theorem sampled_sieve_mixed_test a n xs ps required forbidden (ha:0<a) (hn:0<n)
    (cx:prime_cuts n xs) (catalog:forall q, In q ps <-> term_prime q /\ Nat.divide q (a*n)) :
  ((forall d, In d required -> Nat.divide d (sampled_sieve a n xs)) /\
   (forall d, In d forbidden -> ~Nat.divide d (sampled_sieve a n xs))) <->
  mixed_stride_test (a*n) ps required forbidden a.
Proof.
  unfold mixed_stride_test. rewrite inverse_batch_dvd.
  pose proof (fun d => sampled_sieve_inverse_stride a n d xs ps ha hn cx catalog) as single.
  split.
  - intros [need avoid]. split.
    + intros d hd. exact (proj1 (proj1 (single d) (need d hd))).
    + split.
      * intros d hd. exact (proj2 (proj1 (single d) (need d hd))).
      * intros d hd full dv. apply (avoid d hd). apply (proj2 (single d)). auto.
  - intros [full [base avoid]]. split.
    + intros d hd. apply (proj2 (single d)). auto.
    + intros d hd hit. destruct (proj1 (single d) hit) as [f dv]. exact (avoid d hd f dv).
Qed.

Theorem inverse_batch_feasible N ps required forbidden (pos:0<N) :
  (exists s, 0<s /\ Nat.divide s N /\ mixed_stride_test N ps required forbidden s) <->
  mixed_stride_test N ps required forbidden (inverse_batch N ps required).
Proof.
  split.
  - intros (s & hs & div & full & base & avoid). split; [exact full|].
    split; [apply Nat.divide_refl|]. intros d hd hit need. apply (avoid d hd hit).
    eapply Nat.divide_trans; eassumption.
  - intro test. pose proof (inverse_batch_target N ps required pos) as H.
    exists (inverse_batch N ps required). split; [destruct H; nia|auto].
Qed.

Definition stride_multiple b s := Nat.eqb (Nat.gcd b s) b.

Lemma stride_multiple_spec b s : stride_multiple b s = true <-> Nat.divide b s.
Proof.
  unfold stride_multiple. rewrite Nat.eqb_eq. split.
  - intro eq. rewrite <-eq at 1. apply Nat.gcd_divide_r.
  - intro hit. apply Nat.divide_antisym; auto using Nat.gcd_divide_l,Nat.gcd_greatest,Nat.divide_refl.
Qed.

Definition stride_exclusions N ps ban :=
  map (fun d => inverse_stride N d ps) (filter (fun d => stride_multiple d (fib N)) ban).
Definition stride_allowed b gs s :=
  andb (stride_multiple b s) (forallb (fun g => negb (stride_multiple g s)) gs).

Theorem mixed_stride_exclusions N ps req ban s :
  mixed_stride_test N ps req ban s <-> (forall d, In d req -> Nat.divide d (fib N)) /\
  stride_allowed (inverse_batch N ps req) (stride_exclusions N ps ban) s = true.
Proof.
  unfold mixed_stride_test,stride_allowed,stride_exclusions.
  rewrite Bool.andb_true_iff, stride_multiple_spec, forallb_forall.
  split.
  - intros [full [base avoid]]. split; [exact full|]. split; [exact base|].
    intros g h. apply in_map_iff in h. destruct h as [d [<- h]].
    apply filter_In in h. destruct h as [hd divides]. apply stride_multiple_spec in divides.
    apply Bool.negb_true_iff. destruct (stride_multiple (inverse_stride N d ps) s) eqn:e; auto.
    apply stride_multiple_spec in e. contradiction (avoid d hd divides).
  - intros [full [base avoid]]. split; [exact full|]. split; [exact base|].
    intros d hd hit bad. assert (H:In d (filter (fun v => stride_multiple v (fib N)) ban)).
    { apply filter_In; split; [exact hd|now apply stride_multiple_spec]. }
    specialize (avoid _ (in_map (fun v => inverse_stride N v ps) _ _ H)).
    apply Bool.negb_true_iff in avoid. apply stride_multiple_spec in bad. congruence.
Qed.

Definition stride_tally b gs xs := length (filter (stride_allowed b gs) xs).
Fixpoint stride_count (mass:nat->nat) (b:nat) (gs:list nat) :=
  match gs with nil => mass b | g::gs => stride_count mass b gs - stride_count mass (Nat.lcm b g) gs end.

Lemma stride_multiple_lcm b g s :
  stride_multiple (Nat.lcm b g) s = andb (stride_multiple b s) (stride_multiple g s).
Proof.
  apply Bool.eq_true_iff_eq. rewrite Bool.andb_true_iff, !stride_multiple_spec. split.
  - intros h. split; [exact (Nat.divide_trans _ _ _ (Nat.divide_lcm_l b g) h)|exact (Nat.divide_trans _ _ _ (Nat.divide_lcm_r b g) h)].
  - intros [hb hg]; now apply Nat.lcm_least.
Qed.

Theorem stride_tally_split b g gs xs :
  stride_tally b gs xs = stride_tally b (g::gs) xs + stride_tally (Nat.lcm b g) gs xs.
Proof.
  unfold stride_tally. induction xs as [|s ss IH]; [reflexivity|].
  simpl filter. unfold stride_allowed in *. cbn [forallb] in *. rewrite (stride_multiple_lcm b g s).
  destruct (stride_multiple b s), (stride_multiple g s), (forallb (fun v => negb (stride_multiple v s)) gs);
  simpl; lia.
Qed.

Theorem stride_exclusion_count mass xs gs (base:forall b, mass b = stride_tally b nil xs) :
  forall b, stride_count mass b gs = stride_tally b gs xs.
Proof.
  induction gs as [|g gs IH]; intro b; [apply base|].
  simpl. rewrite !IH. pose proof (stride_tally_split b g gs xs); lia.
Qed.

Theorem stride_divisor_quotient b m s (pos:0<b) :
  (Nat.divide b s /\ Nat.divide s (b*m)) <-> exists! k, Nat.divide k m /\ s=b*k.
Proof.
  split.
  - intros [[k eq] [j hit]]. exists k. split; [split; [exists j|]|intros u [_ hu]]; nia.
  - intros [k [[[j h] eq] _]]. split; [exists k|exists j]; nia.
Qed.
