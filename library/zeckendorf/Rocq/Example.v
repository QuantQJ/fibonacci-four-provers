From Stdlib Require Import Arith Lia List.
Import ListNotations.

Fixpoint fib_pair n : nat*nat :=
  match n with 0 => (0,1) | S k => let '(a,b) := fib_pair k in (b,a+b) end.
Definition fib n := fst (fib_pair n).
Local Lemma fib_step n : fib (S (S n)) = fib n + fib (S n).
Proof. unfold fib. simpl. destruct (fib_pair n); reflexivity. Qed.
Local Lemma fib_positive n : 0 < fib (S n).
Proof. induction n; [cbv; lia|rewrite fib_step; lia]. Qed.
Local Lemma fib_le_next n : fib n <= fib (S n).
Proof. destruct n; [cbv; lia|rewrite fib_step; lia]. Qed.
Local Lemma fib_mono p q : p<=q -> fib p<=fib q.
Proof. induction 1; [lia|pose proof (fib_le_next m); lia]. Qed.

Fixpoint value xs := match xs with [] => 0 | i::rest => fib i + value rest end.
Fixpoint bounded top xs : Prop :=
  match xs with [] => True | i::rest => 2<=i /\ i<top /\ bounded (i-1) rest end.
Definition canonical xs := exists top, bounded top xs.

Local Lemma widen p q xs : bounded p xs -> p<=q -> bounded q xs.
Proof. destruct xs; simpl; intuition lia. Qed.
Local Lemma tighten p q xs : bounded p xs -> value xs < fib q -> bounded q xs.
Proof.
  destruct xs as [|i xs]; simpl; [tauto|]. intros [lo [hi rest]] small.
  assert (i<q) by (destruct (le_dec q i); [pose proof (fib_mono _ _ l); lia|lia]). tauto.
Qed.

Theorem value_bound xs top : 0<top -> bounded top xs -> value xs < fib top.
Proof.
  revert top. induction xs as [|i xs ih]; intros top pos h.
  - destruct top; [lia|apply fib_positive].
  - destruct h as [lo [hi rest]]. specialize (ih (i-1) ltac:(lia) rest).
    pose proof (fib_mono (S i) top ltac:(lia)).
    assert (step : fib (S i)=fib (i-1)+fib i).
    { destruct i; [lia|]. replace (S i-1) with i by lia. apply fib_step. }
    cbn [value]. lia.
Qed.
Theorem head_interval i xs : canonical (i::xs) ->
  fib i <= value (i::xs) /\ value (i::xs) < fib (S i).
Proof.
  intros [top [lo [hi rest]]]. split; [cbn [value]; lia|].
  apply value_bound; cbn [bounded]; intuition lia.
Qed.

Fixpoint greedy w n : list nat :=
  match w with 0 => [] | S k =>
    if fib (S(S k)) <=? n then S(S k) :: greedy k (n-fib (S(S k))) else greedy k n end.

Theorem greedy_bounded w n : n < fib (S(S w)) ->
  bounded (S(S w)) (greedy w n) /\ value (greedy w n) = n.
Proof.
  revert n. induction w as [|w ih]; intros n small.
  - change (n<1) in small. cbn [greedy bounded value]; intuition lia.
  - cbn [greedy]. destruct (fib (S(S w)) <=? n) eqn:test.
    + apply Nat.leb_le in test. pose proof (fib_step (S w)) as step.
      set (r := n-fib (S(S w))). assert (rem : r<fib (S w)) by (unfold r; lia).
      pose proof (fib_le_next (S w)). destruct (ih r ltac:(lia)) as [hb hv].
      cbn [bounded value]. replace (S(S w)-1) with (S w) by lia.
      split; [repeat split; try lia; apply (tighten _ _ _ hb); lia|rewrite hv; unfold r; lia].
    + apply Nat.leb_gt in test. destruct (ih n test) as [hb hv]. split; [eapply widen; eauto|exact hv].
Qed.

Fixpoint seek fuel w a b n :=
  match fuel with 0 => w | S k => if n <? a then w else seek k (S w) b (a+b) n end.
Definition cutoff n := seek (S n) 0 1 2 n.
Local Lemma seek_spec fuel w n : n < fib (S(S w)) + fuel -> (w=0 \/ fib (S w)<=n) ->
  let c := seek fuel w (fib (S(S w))) (fib (S(S(S w)))) n in
  n<fib (S(S c)) /\ (c=0 \/ fib (S c)<=n).
Proof.
  revert w. induction fuel as [|fuel ih]; intros w enough prev; cbn [seek]; [lia|].
  destruct (n <? fib (S(S w))) eqn:test; [apply Nat.ltb_lt in test; tauto|].
  apply Nat.ltb_ge in test. rewrite <- (fib_step (S(S w))). apply ih; [|tauto].
  pose proof (fib_step (S w)). pose proof (fib_positive w). lia.
Qed.
Theorem cutoff_spec n : n<fib (S(S (cutoff n))) /\ (cutoff n=0 \/ fib (S (cutoff n))<=n).
Proof. apply (seek_spec (S n) 0 n); [change (n<1+S n); lia|tauto]. Qed.

Definition encode n := greedy (cutoff n) n.
Theorem value_encode n : value (encode n) = n.
Proof. apply (proj2 (greedy_bounded _ _ (proj1 (cutoff_spec n)))). Qed.
Theorem encode_canonical n : canonical (encode n).
Proof. exists (S(S (cutoff n))). apply (proj1 (greedy_bounded _ _ (proj1 (cutoff_spec n)))). Qed.

Fixpoint lex_less (xs ys : list nat) : Prop :=
  match xs,ys with [],[] => False | [],_::_ => True | _::_,[] => False
  | i::s,j::t => i<j \/ (i=j /\ lex_less s t) end.
Local Lemma smaller_head i j xs ys : canonical (i::xs) -> i<j -> value (i::xs)<value (j::ys).
Proof. intros h lt. pose proof (head_interval _ _ h). pose proof (fib_mono _ _ lt).
  change (value (i::xs)<fib j+value ys). lia. Qed.

Theorem lex_order xs ys : canonical xs -> canonical ys -> (lex_less xs ys <-> value xs < value ys).
Proof.
  revert ys. induction xs as [|i xs ih]; intros [|j ys] hx hy.
  - cbn; lia.
  - destruct hy as [q [lo _]]. destruct j; [lia|]. pose proof (fib_positive j).
    cbn [lex_less value]. lia.
  - cbn [lex_less value]. lia.
  - destruct (Nat.lt_trichotomy i j) as [lt|[eq|gt]].
    + pose proof (smaller_head i j xs ys hx lt). cbn [lex_less]; tauto.
    + subst j. destruct hx as [p [_ [_ tx]]], hy as [q [_ [_ ty]]].
      specialize (ih ys (ex_intro (fun p => bounded p xs) _ tx) (ex_intro (fun q => bounded q ys) _ ty)). cbn [lex_less value].
      rewrite <- Nat.add_lt_mono_l, <- ih. intuition lia.
    + pose proof (smaller_head j i ys xs hy gt). cbn [lex_less]. lia.
Qed.

Local Lemma lex_total xs ys : xs=ys \/ lex_less xs ys \/ lex_less ys xs.
Proof.
  revert ys. induction xs as [|i xs ih]; intros [|j ys]; cbn [lex_less]; try tauto.
  destruct (Nat.lt_trichotomy i j) as [lt|[eq|gt]]; try tauto. subst j.
  destruct (ih ys) as [eq|[lt|gt]]; [subst ys; tauto|tauto|tauto].
Qed.

Theorem value_injective xs ys : canonical xs -> canonical ys -> value xs=value ys -> xs=ys.
Proof.
  intros hx hy eq. destruct (lex_total xs ys) as [h|[h|h]]; [assumption| |].
  - apply (lex_order _ _ hx hy) in h. lia.
  - apply (lex_order _ _ hy hx) in h. lia.
Qed.
Theorem encode_value xs : canonical xs -> encode (value xs)=xs.
Proof. intro h. apply value_injective; [apply encode_canonical|exact h|apply value_encode]. Qed.
Theorem zeckendorf_unique n : exists! xs, canonical xs /\ value xs=n.
Proof.
  exists (encode n). split; [split; [apply encode_canonical|apply value_encode]|].
  intros xs [h v]. rewrite <- v. now apply encode_value.
Qed.
Theorem encode_hundred : encode 100 = [11;6;4].
Proof. reflexivity. Qed.

Theorem bounded_iff xs top : canonical xs -> 0<top -> (bounded top xs <-> value xs < fib top).
Proof. intros [p hp] pos. split; [apply value_bound; exact pos|apply (tighten _ _ _ hp)]. Qed.

Theorem greedy_value w xs : bounded (S(S w)) xs -> greedy w (value xs) = xs.
Proof.
  intro h. destruct (greedy_bounded w (value xs) (value_bound xs (S(S w)) ltac:(lia) h)) as [hb hv].
  apply value_injective; [exists (S(S w)); exact hb|exists (S(S w)); exact h|exact hv].
Qed.

Definition enumerate w := map encode (seq 0 (fib (S(S w)))).
Theorem enumeration_spec w xs : In xs (enumerate w) <-> bounded (S(S w)) xs.
Proof.
  unfold enumerate. rewrite in_map_iff. split.
  - intros [n [<- inside]]. apply in_seq in inside.
    apply (bounded_iff _ (S(S w)) (encode_canonical n) ltac:(lia)). rewrite value_encode. lia.
  - intro h. exists (value xs). split; [apply encode_value; now exists (S(S w))|].
    apply in_seq. pose proof (value_bound xs (S(S w)) ltac:(lia) h). lia.
Qed.
Theorem enumeration_count w : NoDup (enumerate w) /\ length (enumerate w) = fib (S(S w)).
Proof.
  unfold enumerate. split; [|now rewrite length_map, length_seq].
  generalize (seq_NoDup (fib (S(S w))) 0). generalize (seq 0 (fib (S(S w)))).
  intros l nodup. induction nodup as [|n l absent nd ih]; cbn [map]; constructor; [|exact ih].
  intro hit. apply in_map_iff in hit. destruct hit as [m [eq inside]].
  apply (f_equal value) in eq. rewrite !value_encode in eq. subst m. contradiction.
Qed.

Theorem encode_prefix w n (small : n<fib (S w)) :
  encode (fib (S(S w))+n)=S(S w)::encode n.
Proof.
  assert (tail : bounded (S w) (encode n)).
  { apply (bounded_iff _ (S w) (encode_canonical n) ltac:(lia)). now rewrite value_encode. }
  assert (can : canonical (S(S w)::encode n)).
  { exists (S(S(S w))). cbn [bounded]. split; [lia|]. split; [lia|].
    replace (S(S w)-1) with (S w) by lia. exact tail. }
  pose proof (encode_value _ can) as eq. cbn [value] in eq. now rewrite value_encode in eq.
Qed.

Local Lemma shift_seq a n start : seq (a+start) n=map (Nat.add a) (seq start n).
Proof. revert start. induction n; intro start; [reflexivity|]. cbn [seq map].
  rewrite <- Nat.add_succ_r, IHn. reflexivity.
Qed.
Theorem enumeration_split w :
  enumerate (S(S w))=enumerate (S w) ++ map (cons (S(S(S w)))) (enumerate w).
Proof.
  unfold enumerate. rewrite (fib_step (S(S w))), Nat.add_comm, seq_app, map_app.
  f_equal. rewrite Nat.add_0_l.
  replace (seq (fib (S(S(S w)))) (fib (S(S w)))) with
    (map (Nat.add (fib (S(S(S w))))) (seq 0 (fib (S(S w))))) by
    (rewrite <- shift_seq, Nat.add_0_r; reflexivity).
  rewrite !map_map. apply map_ext_in. intros n hn. apply in_seq in hn. apply encode_prefix; lia.
Qed.

Definition tally k (rows : list (list nat)) := length (filter (fun xs => length xs =? k) rows).
Definition weight_count w k := tally k (enumerate w).
Local Lemma tally_app k x y : tally k (x++y)=tally k x+tally k y.
Proof. unfold tally. now rewrite filter_app,length_app. Qed.
Local Lemma tally_prepend i k rows :
  tally (S k) (map (cons i) rows)=tally k rows.
Proof.
  unfold tally. induction rows as [|x rows ih]; [reflexivity|].
  cbn [map filter length Nat.eqb]. destruct (length x =? k); cbn; lia.
Qed.
Local Lemma tally_prepend_zero i rows : tally 0 (map (cons i) rows)=0.
Proof. unfold tally. induction rows; cbn; assumption || reflexivity. Qed.
Theorem weight_step w k : weight_count (S(S w)) (S k)=weight_count (S w) (S k)+weight_count w k.
Proof. unfold weight_count. now rewrite enumeration_split,tally_app,tally_prepend. Qed.

Local Lemma two_step (P : nat -> Prop) : P 0 -> P 1 -> (forall w, P w -> P (S w) -> P (S(S w))) -> forall w, P w.
Proof. intros a b step w. enough (P w /\ P (S w)) by tauto.
  induction w as [|w [x y]]; [tauto|split; [exact y|now apply step]]. Qed.
Theorem weight_zero w : weight_count w 0=1.
Proof. apply (two_step (fun j => weight_count j 0=1)); try reflexivity.
  intros j x y. unfold weight_count in *. now rewrite enumeration_split,tally_app,tally_prepend_zero,Nat.add_0_r. Qed.

Fixpoint binomial n k :=
  match n,k with _,0 => 1 | 0,S _ => 0 | S m,S j => binomial m j+binomial m (S j) end.
Local Lemma binomial_zero n : binomial n 0=1.
Proof. destruct n; reflexivity. Qed.
Local Lemma binomial_support n : forall k, 0<binomial n k <-> k<=n.
Proof.
  induction n as [|n ih]; intros [|k]; try rewrite binomial_zero; try (cbn;lia).
  change (0<binomial n k+binomial n (S k) <-> S k<=S n).
  specialize (ih k) as a. specialize (ih (S k)) as b. lia.
Qed.
Theorem weight_binomial w k : weight_count w k=binomial (S w-k) k.
Proof.
  revert w k. apply (two_step (fun w => forall k, weight_count w k=binomial (S w-k) k)).
  - intros [|[|k]]; reflexivity.
  - intros [|[|[|k]]]; reflexivity.
  - intros w iw jw [|k]; [rewrite weight_zero,binomial_zero; reflexivity|].
    rewrite weight_step,jw,iw. destruct (le_dec k (S w)) as [fit|over].
    + replace (S(S(S w))-S k) with (S (S w-k)) by lia.
      replace (S(S w)-S k) with (S w-k) by lia. cbn [binomial]. lia.
    + replace (S(S(S w))-S k) with 0 by lia. replace (S(S w)-S k) with 0 by lia.
      replace (S w-k) with 0 by lia. destruct k; [lia|reflexivity].
Qed.
Theorem weight_possible w k : 0<weight_count w k <-> 2*k<=S w.
Proof. rewrite weight_binomial,binomial_support. lia. Qed.

Definition total_weight w := fold_right Nat.add 0 (map (@length nat) (enumerate w)).
Local Lemma total_prepend i (rows : list (list nat)) :
  fold_right Nat.add 0 (map (@length nat) (map (cons i) rows)) =
  fold_right Nat.add 0 (map (@length nat) rows)+length rows.
Proof. induction rows; cbn; lia. Qed.
Local Lemma sum_append (x y : list nat) : fold_right Nat.add 0 (x++y) =
  fold_right Nat.add 0 x+fold_right Nat.add 0 y.
Proof. induction x; cbn; lia. Qed.
Theorem total_weight_step w :
  total_weight (S(S w))=total_weight (S w)+total_weight w+fib (S(S w)).
Proof. unfold total_weight. rewrite enumeration_split,map_app,sum_append,total_prepend,(proj2 (enumeration_count w)). lia. Qed.
Theorem total_weight_formula w :
  5*total_weight w=(2*w+2)*fib w+w*fib (S w).
Proof.
  apply (two_step (fun j => 5*total_weight j=(2*j+2)*fib j+j*fib (S j))); try reflexivity.
  intros j a b. rewrite total_weight_step, (fib_step (S j)), (fib_step j).
  rewrite (fib_step j) in b. nia.
Qed.

Definition cumulative n := fold_right Nat.add 0 (map (@length nat) (map encode (seq 0 n))).
Theorem cumulative_block w n (fits : n<=fib (S w)) :
  cumulative (fib (S(S w))+n)=total_weight w+cumulative n+n.
Proof.
  set (a:=fib (S(S w))).
  assert (eq : map encode (seq a n)=map (cons (S(S w))) (map encode (seq 0 n))).
  { replace (seq a n) with (map (Nat.add a) (seq 0 n)) by (rewrite <- shift_seq,Nat.add_0_r;reflexivity).
    rewrite !map_map. apply map_ext_in. intros j hj. apply in_seq in hj.
    apply encode_prefix; lia. }
  unfold cumulative, total_weight, enumerate. fold a. rewrite seq_app, Nat.add_0_l, !map_app.
  rewrite sum_append,eq,total_prepend,length_map,length_seq. lia.
Qed.
Fixpoint digit_sum (seen : nat) xs :=
  match xs with
  | [] => 0
  | i::rest => let w:=i-2 in
    ((2*w+2)*fib w+w*fib (S w))/5 + seen*fib i + digit_sum (S seen) rest
  end.
Theorem digit_sum_correct xs (can : canonical xs) : forall seen,
  digit_sum seen xs=cumulative (value xs)+seen*value xs.
Proof.
  induction xs as [|i xs ih]; intro seen; [cbn [digit_sum value]; unfold cumulative; cbn; lia|].
  destruct can as [top [lo [hi tail]]]. set (w:=i-2).
  assert (idx : S(S w)=i) by (unfold w; lia).
  assert (fits : value xs<=fib (S w)).
  { pose proof (value_bound xs (i-1) ltac:(lia) tail). replace (S w) with (i-1) by lia. lia. }
  specialize (ih (ex_intro (fun cap => bounded cap xs) _ tail) (S seen)).
  cbn [digit_sum value]. fold w. rewrite <- (total_weight_formula w).
  replace (5*total_weight w/5) with (total_weight w) by (rewrite Nat.mul_comm, Nat.div_mul by lia;reflexivity).
  rewrite ih, <- idx, cumulative_block by exact fits. ring.
Qed.
Theorem cumulative_from_digits n : digit_sum 0 (encode n)=cumulative n.
Proof. rewrite digit_sum_correct by apply encode_canonical. rewrite value_encode. lia. Qed.

Local Lemma binomial_diagonal n : binomial n n=1.
Proof. induction n; [reflexivity|].
  change (binomial n n+binomial n (S n)=1). pose proof (binomial_support n (S n)). lia.
Qed.
Local Lemma binomial_next_diagonal n : binomial (S n) n=S n.
Proof. induction n; [reflexivity|]. change (binomial (S n) n+binomial (S n) (S n)=S(S n)).
  rewrite IHn,binomial_diagonal. lia. Qed.
Theorem maximal_weight_counts m : weight_count (2*m) m=S m /\ weight_count (S (2*m)) (S m)=1.
Proof. rewrite !weight_binomial. replace (S (2*m)-m) with (S m) by lia.
  replace (S(S (2*m))-S m) with (S m) by lia. split; [apply binomial_next_diagonal|apply binomial_diagonal].
Qed.
Theorem cumulative_hundred : cumulative 100=261.
Proof. rewrite <- cumulative_from_digits, encode_hundred. reflexivity. Qed.

From Stdlib Require Import ZArith.
Definition evaluate (z : Z) (rows : list (list nat)) :=
  fold_right Z.add 0%Z (map (fun xs => (z^Z.of_nat (length xs))%Z) rows).
Definition prefix_eval z n := evaluate z (map encode (seq 0 n)).
Local Lemma eval_append z a b : evaluate z (a++b)=(evaluate z a+evaluate z b)%Z.
Proof. unfold evaluate. induction a; cbn [app map fold_right]; [ring|rewrite IHa; ring]. Qed.
Theorem eval_prepend z i rows : evaluate z (map (cons i) rows)=(z*evaluate z rows)%Z.
Proof. unfold evaluate. induction rows; cbn [map fold_right length]; [ring|].
  rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite IHrows. ring. Qed.

Fixpoint width_poly (z : Z) (w : nat) : Z :=
  match w with O => 1 | S j => match j with O => 1+z | S i => width_poly z j+z*width_poly z i end end%Z.
Theorem width_polynomial z w : evaluate z (enumerate w)=width_poly z w.
Proof. apply (two_step (fun j => evaluate z (enumerate j)=width_poly z j)).
  - reflexivity.
  - change (1+(z^1+0)=1+z)%Z. rewrite Z.pow_1_r. ring.
  - intros j a b. rewrite enumeration_split,eval_append,eval_prepend,a,b. reflexivity.
Qed.
Theorem prefix_rows_block w n (fits : n<=fib (S w)) :
  map encode (seq 0 (fib (S(S w))+n)) =
  enumerate w ++ map (cons (S(S w))) (map encode (seq 0 n)).
Proof.
  set (a:=fib (S(S w))).
  assert (eq : map encode (seq a n)=map (cons (S(S w))) (map encode (seq 0 n))).
  { replace (seq a n) with (map (Nat.add a) (seq 0 n)) by (rewrite <- shift_seq,Nat.add_0_r;reflexivity).
    rewrite !map_map. apply map_ext_in. intros j hj. apply in_seq in hj. apply encode_prefix; lia. }
  unfold enumerate. rewrite seq_app,Nat.add_0_l,map_app. now rewrite eq.
Qed.
Theorem prefix_polynomial_block z w n (fits : n<=fib (S w)) :
  prefix_eval z (fib (S(S w))+n)=(width_poly z w+z*prefix_eval z n)%Z.
Proof.
  unfold prefix_eval. rewrite prefix_rows_block by exact fits.
  now rewrite eval_append,eval_prepend,width_polynomial.
Qed.
Fixpoint digit_eval (z : Z) (xs : list nat) : Z :=
  match xs with [] => 0%Z | i::rest => (width_poly z (i-2)+z*digit_eval z rest)%Z end.
Theorem digit_eval_correct z xs (can : canonical xs) : digit_eval z xs=prefix_eval z (value xs).
Proof.
  induction xs as [|i xs ih]; [reflexivity|]. destruct can as [top [lo [hi tail]]].
  set (w:=i-2). assert (idx : S(S w)=i) by (unfold w; lia).
  assert (fits : value xs<=fib (S w)).
  { pose proof (value_bound xs (i-1) ltac:(lia) tail). replace (S w) with (i-1) by lia. lia. }
  specialize (ih (ex_intro (fun cap => bounded cap xs) _ tail)).
  cbn [digit_eval value]. fold w. rewrite ih. rewrite <- idx at 1. symmetry. now apply prefix_polynomial_block.
Qed.
Theorem prefix_from_digits z n : prefix_eval z n=digit_eval z (encode n).
Proof. now rewrite digit_eval_correct, value_encode by apply encode_canonical. Qed.

Definition even_count (rows : list (list nat)) := length (filter (fun xs => Nat.even (length xs)) rows).
Definition even_below n := even_count (map encode (seq 0 n)).
Local Lemma parity_sign n : ((-1)^Z.of_nat n)%Z=(if Nat.even n then 1 else -1)%Z.
Proof. induction n; [reflexivity|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
  rewrite Nat.even_succ,<-Nat.negb_even,IHn. destruct (Nat.even n); reflexivity. Qed.
Local Lemma signed_count rows : evaluate (-1) rows=(2*Z.of_nat (even_count rows)-Z.of_nat (length rows))%Z.
Proof. induction rows as [|xs rows ih]; [reflexivity|].
  change (((-1)^Z.of_nat (length xs)+evaluate (-1) rows)%Z=(2*Z.of_nat (even_count (xs::rows))-Z.of_nat (length (xs::rows)))%Z).
  rewrite parity_sign,ih. unfold even_count. cbn [filter length].
  destruct (Nat.even (length xs)); cbn [length]; lia.
Qed.
Theorem parity_difference n : prefix_eval (-1) n=(2*Z.of_nat (even_below n)-Z.of_nat n)%Z.
Proof. unfold prefix_eval,even_below. rewrite signed_count,length_map,length_seq. reflexivity. Qed.

Theorem parity_shift_three w : width_poly (-1) (w+3)=(-width_poly (-1) w)%Z.
Proof. replace (w+3) with (S(S(S w))) by lia.
  change (((width_poly (-1) (S w)+(-1)*width_poly (-1) w)+(-1)*width_poly (-1) (S w))= -width_poly (-1) w)%Z.
  ring. Qed.
Theorem parity_period_six w : width_poly (-1) (w+6)=width_poly (-1) w.
Proof. replace (w+6) with (w+3+3) by lia. rewrite !parity_shift_three. lia. Qed.
Definition phase w : Z := match (w mod 6)%nat with O | 5%nat => 1 | 2%nat | 3%nat => -1 | _ => 0 end%Z.
Theorem parity_cycle w : width_poly (-1) w=phase w.
Proof.
  assert (fold : forall r k, width_poly (-1) (r+6*k)=width_poly (-1) r).
  { intros r k. induction k; [rewrite Nat.mul_0_r,Nat.add_0_r;reflexivity|].
    rewrite Nat.mul_succ_r,Nat.add_assoc,parity_period_six. exact IHk. }
  pose proof (fold (w mod 6) (w/6)) as eq.
  replace (w mod 6+6*(w/6)) with w in eq by (pose proof (Nat.Div0.div_mod w 6); lia).
  rewrite eq. unfold phase. pose proof (Nat.mod_upper_bound w 6 ltac:(lia)).
  destruct (w mod 6) as [|[|[|[|[|[|j]]]]]]; reflexivity || lia.
Qed.
Theorem fibonacci_parity_balance w : (2*Z.of_nat (even_below (fib (S(S w))))-Z.of_nat (fib (S(S w))))%Z=phase w.
Proof. rewrite <- parity_difference,<- parity_cycle,<- width_polynomial. reflexivity. Qed.
Local Lemma phase_bound w : (Z.abs (phase w)<=1)%Z.
Proof. unfold phase. destruct (w mod 6) as [|[|[|[|[|[|j]]]]]]; discriminate || cbv; lia. Qed.
Theorem parity_digit_bound xs : (Z.abs (digit_eval (-1) xs)<=Z.of_nat (length xs))%Z.
Proof.
  induction xs as [|i xs ih]; [reflexivity|]. cbn [length digit_eval]. rewrite parity_cycle.
  replace ((-1)*digit_eval (-1) xs)%Z with (-digit_eval (-1) xs)%Z by ring.
  pose proof (Z.abs_triangle (phase (i-2)) (-digit_eval (-1) xs)).
  rewrite Z.abs_opp in H. pose proof (phase_bound (i-2)). lia.
Qed.
Theorem prefix_parity_bound n : (Z.abs (2*Z.of_nat (even_below n)-Z.of_nat n)<=Z.of_nat (length (encode n)))%Z.
Proof. rewrite <- parity_difference,prefix_from_digits. apply parity_digit_bound. Qed.

Fixpoint parity_chain b m :=
  match m with 0 => [] | S j => (6*j+b+3)::(6*j+b)::parity_chain b j end.
Theorem parity_chain_valid b m (base : 2<=b) :
  bounded (6*m+b-1) (parity_chain b m) /\ length (parity_chain b m)=2*m.
Proof. induction m as [|m [tail len]]; [split; reflexivity|].
  cbn [parity_chain bounded length]. repeat split; lia || assumption.
Qed.
Theorem parity_chain_values m :
  digit_eval (-1) (parity_chain 5 m)=(2*Z.of_nat m)%Z /\ digit_eval (-1) (parity_chain 2 m)=(-2*Z.of_nat m)%Z.
Proof.
  induction m as [|m [a b]]; [split; reflexivity|].
  cbn [parity_chain digit_eval]. rewrite !parity_cycle. unfold phase.
  assert (rem : forall j, j<6 -> (6*m+j) mod 6=j).
  { intros j hj. rewrite (Nat.mul_comm 6 m), Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
  replace (6*m+5+3-2) with (6*(S m)+0) by lia.
  replace (6*S m+0) with (S m*6) by lia. rewrite Nat.Div0.mod_mul.
  replace (6*m+5-2) with (6*m+3) by lia. replace (6*m+2+3-2) with (6*m+3) by lia.
  replace (6*m+2-2) with (6*m+0) by lia. rewrite !rem by lia. rewrite a,b. lia.
Qed.
Theorem parity_bound_attained m : exists a b, length (encode a)=2*m /\ length (encode b)=2*m /\
  (2*Z.of_nat (even_below a)-Z.of_nat a=2*Z.of_nat m)%Z /\ (2*Z.of_nat (even_below b)-Z.of_nat b= -2*Z.of_nat m)%Z.
Proof.
  destruct (parity_chain_valid 5 m ltac:(lia)) as [va la], (parity_chain_valid 2 m ltac:(lia)) as [vb lb].
  assert (ca : canonical (parity_chain 5 m)) by (eexists;exact va).
  assert (cb : canonical (parity_chain 2 m)) by (eexists;exact vb).
  exists (value (parity_chain 5 m)), (value (parity_chain 2 m)).
  rewrite <- !parity_difference,!prefix_from_digits,!encode_value by assumption.
  pose proof (parity_chain_values m). tauto.
Qed.

Theorem parity_extend xs (s : Z) : canonical xs -> (-1<=s<=1)%Z ->
  exists i, canonical (i::xs) /\ digit_eval (-1) (i::xs)=(s-digit_eval (-1) xs)%Z.
Proof.
  intros [cap hcap] hs.
  assert (step : forall r, phase (6*cap+r)=s ->
    exists i, canonical (i::xs) /\ digit_eval (-1) (i::xs)=(s-digit_eval (-1) xs)%Z).
  { intros r phase_ok. set (i:=6*cap+r+2). exists i. split.
    - exists (S i). cbn [bounded]. repeat split; [unfold i; lia|lia|].
      apply (widen cap); [exact hcap|unfold i; lia].
    - cbn [digit_eval]. rewrite parity_cycle. replace (i-2) with (6*cap+r) by (unfold i; lia).
      rewrite phase_ok. ring. }
  assert (rem : forall r, r<6 -> (6*cap+r) mod 6=r).
  { intros r hr. rewrite (Nat.mul_comm 6 cap), Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small by lia.
    reflexivity. }
  assert (s= -1 \/ s=0 \/ s=1)%Z by lia. destruct H as [H | [H | H]]; subst s.
  - apply (step 2). unfold phase. rewrite rem by lia. reflexivity.
  - apply (step 1). unfold phase. rewrite rem by lia. reflexivity.
  - apply (step 0). unfold phase. rewrite rem by lia. reflexivity.
Qed.

Theorem parity_digit_spectrum k d : (-Z.of_nat k<=d<=Z.of_nat k)%Z ->
  exists xs, canonical xs /\ length xs=k /\ digit_eval (-1) xs=d.
Proof.
  revert d. induction k as [|k ih]; intros d bounds.
  - exists []. split; [exists 0; exact I|]. cbn. lia.
  - set (s:=if Z.ltb d 0 then (-1)%Z else if Z.ltb 0 d then 1%Z else 0%Z).
    assert (ok : ((-1<=s<=1) /\ -Z.of_nat k<=s-d<=Z.of_nat k)%Z).
    { unfold s. destruct (Z.ltb_spec d 0); [lia|]. destruct (Z.ltb_spec 0 d); lia. }
    destruct (ih (s-d)%Z (proj2 ok)) as [xs [valid [len val]]].
    destruct (parity_extend xs s valid (proj1 ok)) as [i [head eq]].
    exists (i::xs). split; [exact head|]. split; [cbn;lia|rewrite eq,val;ring].
Qed.

Theorem prefix_parity_spectrum k d :
  (exists n, length (encode n)=k /\ (2*Z.of_nat (even_below n)-Z.of_nat n=d)%Z) <->
  (Z.abs d<=Z.of_nat k)%Z.
Proof.
  split.
  - intros [n [<- <-]]. apply prefix_parity_bound.
  - intro bound. destruct (parity_digit_spectrum k d ltac:(lia)) as [xs [h [len eq]]].
    exists (value xs). rewrite <- parity_difference,prefix_from_digits,encode_value by exact h.
    tauto.
Qed.

Definition count_before n k := tally k (map encode (seq 0 n)).
Theorem count_block w n k (fits : n<=fib (S w)) :
  count_before (fib (S(S w))+n) k=binomial (S w-k) k+
  match k with 0 => 0 | S j => count_before n j end.
Proof. unfold count_before. rewrite prefix_rows_block by exact fits.
  rewrite tally_app, <- weight_binomial. unfold weight_count.
  destruct k; [rewrite tally_prepend_zero|rewrite tally_prepend]; reflexivity.
Qed.

Fixpoint digit_count xs k :=
  match xs with [] => 0 | i::rest => binomial (S (i-2)-k) k +
    match k with 0 => 0 | S j => digit_count rest j end end.
Theorem digit_count_correct xs (valid : canonical xs) k :
  digit_count xs k=count_before (value xs) k.
Proof. revert valid k. induction xs as [|i xs ih]; intros valid k; [reflexivity|].
  destruct valid as [top [lo [hi tail]]]. set (w:=i-2).
  assert (idx : S(S w)=i) by (unfold w; lia).
  assert (fits : value xs<=fib (S w)).
  { pose proof (value_bound xs (i-1) ltac:(lia) tail). replace (S w) with (i-1) by lia. lia. }
  pose proof (count_block w (value xs) k fits) as eq. rewrite idx in eq.
  specialize (ih (ex_intro (fun cap => bounded cap xs) _ tail)).
  cbn [digit_count value]. fold w. rewrite eq. destruct k; [reflexivity|now rewrite ih].
Qed.
Theorem count_from_digits n k : count_before n k=digit_count (encode n) k.
Proof. now rewrite digit_count_correct, value_encode by apply encode_canonical. Qed.
Theorem count_hundred : map (count_before 100) (seq 0 6)=[1;10;33;40;15;1].
Proof.
  transitivity (map (digit_count [11;6;4]) (seq 0 6)).
  - apply map_ext. intro k. now rewrite count_from_digits,encode_hundred.
  - reflexivity.
Qed.

Theorem count_next n k : count_before (S n) k=count_before n k+
  (if length (encode n)=?k then 1 else 0).
Proof. unfold count_before. replace (S n) with (n+1) by lia. rewrite seq_app,Nat.add_0_l,map_app,tally_app.
  unfold tally at 2. cbn [seq map filter length]. destruct (length (encode n)=?k); reflexivity.
Qed.
Theorem count_mono a b k : a<=b -> count_before a k<=count_before b k.
Proof. induction 1; [lia|rewrite count_next;lia]. Qed.
Theorem count_strict a b k : a<b -> length (encode a)=k -> count_before a k<count_before b k.
Proof. intros lo hit. pose proof (count_mono (S a) b k lo). rewrite count_next,hit,Nat.eqb_refl in H. lia. Qed.
Local Lemma rank_exists n k r : r<count_before n k ->
  exists a, a<n /\ length (encode a)=k /\ count_before a k=r.
Proof. induction n as [|n ih]; intro hr; [cbn [count_before tally] in hr; inversion hr|].
  destruct (lt_dec r (count_before n k)) as [h|h].
  - destruct (ih h) as [a [lo [ha ra]]]. exists a. intuition lia.
  - rewrite count_next in hr. destruct (Nat.eqb_spec (length (encode n)) k); [exists n; intuition lia|lia].
Qed.
Theorem rank_unique n k r : r<count_before n k <->
  exists! a, a<n /\ length (encode a)=k /\ count_before a k=r.
Proof.
  split.
  - intro hr. destruct (rank_exists n k r hr) as [a [lo [ha ra]]].
    exists a. split; [tauto|]. intros b [lb [hb rb]]. destruct (Nat.lt_trichotomy a b) as [h|[h|h]].
    + pose proof (count_strict a b k h ha). lia.
    + exact h.
    + pose proof (count_strict b a k h hb). lia.
  - intros [a [[lo [ha <-]] _]]. now apply count_strict.
Qed.

Theorem count_fibonacci w k : count_before (fib (S(S w))) k=binomial (S w-k) k.
Proof. apply weight_binomial. Qed.

Fixpoint comb_rank (xs : list nat) :=
  match xs with [] => 0 | i::rest => binomial (i-2-length rest) (S (length rest))+comb_rank rest end.
Theorem combinadic_sum xs : digit_count xs (length xs)=comb_rank xs.
Proof. induction xs; [reflexivity|]. cbn [length digit_count comb_rank Nat.sub]. now rewrite IHxs. Qed.
Theorem combinadic_rank xs (valid : canonical xs) : count_before (value xs) (length xs)=comb_rank xs.
Proof. now rewrite <- digit_count_correct,combinadic_sum. Qed.

Fixpoint unrank w k r :=
  match w with
  | 0 => 0
  | S prev =>
    match prev with
    | 0 => if k=?0 then 0 else 1
    | S j =>
      let split := binomial (S prev-k) k in
      if r <? split then unrank prev k r
      else fib (S(S prev)) + unrank j (k-1) (r-split)
    end
  end.
Theorem unrank_inverse w n k : n<fib (S(S w)) -> length (encode n)=k ->
  unrank w k (count_before n k)=n.
Proof.
  revert w n k. apply (two_step (fun w => forall n k, n<fib (S(S w)) -> length (encode n)=k ->
    unrank w k (count_before n k)=n)).
  - intros n k bound hit. change (n<1) in bound. cbn [unrank]. lia.
  - intros [|[|n]] k bound <-; [reflexivity|reflexivity|change (S(S n)<2) in bound;lia].
  - intros w low high n k bound hit.
    set (pivot:=fib (S(S(S w)))). set (split:=binomial (S(S w)-k) k).
    assert (cuts : count_before pivot k=split) by apply count_fibonacci.
    change ((if count_before n k <? split then unrank (S w) k (count_before n k)
      else pivot+unrank w (k-1) (count_before n k-split))=n).
    destruct (lt_dec n pivot) as [lt|ge].
    + pose proof (count_strict n pivot k lt hit) as h. rewrite cuts in h.
      apply Nat.ltb_lt in h. rewrite h. now apply high.
    + set (t:=n-pivot).
      assert (eq : n=pivot+t) by (unfold t;lia).
      assert (fits : t<fib (S(S w))).
      { rewrite fib_step in bound. fold pivot in bound. lia. }
      assert (digits : encode n=S(S(S w))::encode t) by (rewrite eq; now apply encode_prefix).
      rewrite digits in hit. cbn [length] in hit.
      assert (rank : count_before n k=split+count_before t (k-1)).
      { rewrite eq. unfold pivot. rewrite count_block by lia. unfold split. destruct k as [|j]; [lia|].
        replace (S j-1) with j by lia. reflexivity. }
      assert (skip : (count_before n k <? split)=false) by (apply Nat.ltb_ge;lia).
      rewrite skip,rank. replace (split+count_before t (k-1)-split) with (count_before t (k-1)) by lia.
      rewrite low by lia. lia.
Qed.

Definition select_before n k r :=
  if r <? digit_count (encode n) k then Some (unrank (cutoff n) k r) else None.
Theorem select_spec n k r a : select_before n k r=Some a <->
  a<n /\ length (encode a)=k /\ count_before a k=r.
Proof.
  unfold select_before. rewrite <- count_from_digits.
  destruct (Nat.ltb_spec r (count_before n k)) as [hr|hr].
  - apply rank_unique in hr. destruct hr as [x [[lo [hx rx]] uniq]].
    pose proof (cutoff_spec n) as cut.
    pose proof (unrank_inverse (cutoff n) x k ltac:(lia) hx) as inv. rewrite rx in inv. rewrite inv.
    split; [intro e;inversion e;subst;tauto|intro h;now rewrite (uniq a h)].
  - split; [discriminate|]. intros [lo [ha ra]]. pose proof (count_strict a n k lo ha). lia.
Qed.
Theorem select_out_of_range n k r : select_before n k r=None <-> count_before n k<=r.
Proof. unfold select_before. rewrite <- count_from_digits.
  destruct (Nat.ltb_spec r (count_before n k)); split; try discriminate; auto; lia.
Qed.
Theorem select_hundred :
  select_before 100 3 0=Some 12 /\ select_before 100 3 39=Some 99 /\ select_before 100 3 40=None.
Proof. repeat split;reflexivity. Qed.

Theorem value_append xs ys : value (xs++ys)=value xs+value ys.
Proof. induction xs; simpl; lia. Qed.

Theorem prefix_tail_bound xs ys i t :
  bounded t ((xs++[i])++ys) <-> bounded t (xs++[i]) /\ bounded (i-1) ys.
Proof. revert t. induction xs as [|j xs IH]; intro t; simpl; [tauto|rewrite IH; tauto]. Qed.

Local Lemma last_index_min xs i t : bounded t (xs++[i]) -> 2<=i.
Proof. revert t. induction xs as [|j xs IH]; simpl; [tauto|intros t [_ [_ rest]]; now apply (IH (j-1))]. Qed.

Theorem prefix_completion xs i r (h : canonical (xs++[i])) (small : r<fib(i-1)) :
  encode (value (xs++[i])+r)=(xs++[i])++encode r.
Proof.
  destruct h as [t pre]. pose proof (last_index_min _ _ _ pre).
  assert (tail : bounded (i-1) (encode r)).
  { apply (proj2 (bounded_iff (encode r) (i-1) (encode_canonical r) ltac:(lia))). now rewrite value_encode. }
  assert (full : canonical ((xs++[i])++encode r)).
  { exists t. now apply prefix_tail_bound. }
  pose proof (encode_value _ full) as eq. now rewrite value_append,value_encode in eq.
Qed.

Theorem prefix_interval xs i n (h : canonical (xs++[i])) :
  (exists ys, encode n=(xs++[i])++ys) <-> value (xs++[i])<=n /\ n<value (xs++[i])+fib (i-1).
Proof.
  split.
  - intros [ys eq]. destruct (encode_canonical n) as [t legal]. rewrite eq in legal.
    apply prefix_tail_bound in legal as [pre tail]. pose proof (last_index_min _ _ _ pre).
    pose proof (value_bound ys (i-1) ltac:(lia) tail). apply (f_equal value) in eq.
    rewrite value_encode,value_append in eq; lia.
  - intros [lo hi]. exists (encode (n-value(xs++[i]))).
    pose proof (prefix_completion _ _ (n-value(xs++[i])) h ltac:(lia)) as eq.
    now replace (value(xs++[i])+(n-value(xs++[i]))) with n in eq by lia.
Qed.

Theorem prefix_interval_example n : (exists ys, encode n=[11;6]++ys) <-> 97<=n /\ n<102.
Proof. apply (prefix_interval [11] 6 n). exists 12. simpl; lia. Qed.

Theorem prefix_count_shift xs i r k (can : canonical (xs++[i])) :
  r<=fib(i-1) -> count_before (value(xs++[i])+r) (length(xs++[i])+k) =
    count_before (value(xs++[i])) (length(xs++[i])+k) + count_before r k.
Proof.
  induction r as [|r IH]; intro fits.
  - replace (value(xs++[i])+0) with (value(xs++[i])) by lia.
    replace (count_before 0 k) with 0 by reflexivity. lia.
  - rewrite Nat.add_succ_r, !count_next, IH by lia.
    rewrite prefix_completion by (assumption || lia). rewrite (length_app (xs++[i]) (encode r)).
    destruct (Nat.eqb_spec (length(encode r)) k) as [eq|neq].
    + subst k. rewrite Nat.eqb_refl. lia.
    + destruct (Nat.eqb_spec (length(xs++[i])+length(encode r)) (length(xs++[i])+k)); lia.
Qed.

Theorem prefix_weight_count xs i k (can : canonical (xs++[i])) :
  count_before (value(xs++[i])+fib(i-1)) (length(xs++[i])+k) =
  count_before (value(xs++[i])) (length(xs++[i])+k) + binomial (S(i-3)-k) k.
Proof.
  rewrite prefix_count_shift by (assumption || lia). f_equal.
  destruct can as [t legal]. pose proof (last_index_min _ _ _ legal).
  assert (eq : fib(i-1)=fib(S(S(i-3)))).
  { destruct (Nat.eq_dec i 2) as [->|neq]; [reflexivity|f_equal;lia]. }
  rewrite eq. apply count_fibonacci.
Qed.

Theorem prefix_select_shift xs i k r a (can : canonical (xs++[i]))
    (hit : select_before (fib(i-1)) k r=Some a) :
  select_before (value(xs++[i])+fib(i-1)) (length(xs++[i])+k)
    (count_before (value(xs++[i])) (length(xs++[i])+k)+r)=Some (value(xs++[i])+a).
Proof.
  apply select_spec in hit as [small [len rank]]. apply select_spec.
  split; [lia|]. split.
  - rewrite prefix_completion by assumption. now rewrite length_app,len.
  - rewrite prefix_count_shift by (assumption || lia). now rewrite rank.
Qed.
