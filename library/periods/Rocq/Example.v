From Stdlib Require Import Arith Lia List Permutation.
Fixpoint orbit {A : Type} (f : A -> A) (x : A) (n : nat) : A :=
  match n with 0 => x | S j => f (orbit f x j) end.

Section Iteration.
Context {A : Type} (f : A -> A) (x : A).
Theorem orbit_add m n : orbit f x (m+n) = orbit f (orbit f x m) n.
Proof. induction n; [now rewrite Nat.add_0_r|]. rewrite Nat.add_succ_r. cbn. now rewrite IHn. Qed.
Theorem return_shift p n (h : orbit f x p = x) : orbit f x (p+n) = orbit f x n.
Proof. now rewrite orbit_add, h. Qed.
Theorem return_multiple p k (h : orbit f x p = x) : orbit f x (p*k) = x.
Proof. induction k; [now rewrite Nat.mul_0_r|]. now rewrite Nat.mul_succ_r, orbit_add, IHk. Qed.
Theorem reduce_index p n (h : orbit f x p = x) : orbit f x n = orbit f x (n mod p).
Proof.
  destruct p as [|p]; [now rewrite Nat.mod_0_r|].
  rewrite (Nat.div_mod n (S p)) at 1 by lia. now rewrite orbit_add, return_multiple.
Qed.
End Iteration.

Definition pair := (nat*nat)%type.
Definition next (x : pair) : pair := (snd x, fst x+snd x).
Definition residue d (x : pair) : pair := (fst x mod d,snd x mod d).
Definition step d (x : pair) := residue d (next x).

Theorem residue_orbit d n x : residue d (orbit next x n) = orbit (step d) (residue d x) n.
Proof.
  induction n as [|n ih]; [reflexivity|]. cbn [orbit]. rewrite <- ih.
  unfold step, residue, next. cbn [fst snd].
  rewrite Nat.Div0.mod_mod, <- Nat.Div0.add_mod. reflexivity.
Qed.
Fixpoint fibs (n : nat) : pair :=
  match n with 0 => (0,1) | S j => let '(a,b) := fibs j in (b,a+b) end.
Definition fib n := fst (fibs n).
Theorem fib_pair n : orbit next (0,1) n = (fib n, fib (S n)).
Proof.
  assert (state : forall k, orbit next (0,1) k = fibs k).
  { intro k; induction k; [reflexivity|]. cbn [orbit fibs]. rewrite IHk.
    destruct (fibs k); reflexivity. }
  rewrite state. unfold fib. cbn [fibs]. destruct (fibs n); reflexivity.
Qed.
Theorem fib_period d p n (h : orbit (step d) (residue d (0,1)) p = residue d (0,1)) :
  fib n mod d = fib (n mod p) mod d.
Proof. pose proof (reduce_index _ _ p n h) as e.
  rewrite <- !residue_orbit, !fib_pair in e. exact (f_equal fst e).
Qed.
Theorem fib_mod_two n : fib n mod 2 = fib (n mod 3) mod 2.
Proof. apply fib_period. reflexivity. Qed.
Theorem fib_mod_five n : fib n mod 5 = fib (n mod 20) mod 5.
Proof. apply fib_period. reflexivity. Qed.
Theorem fib_last_digit n : fib n mod 10 = fib (n mod 60) mod 10.
Proof. apply fib_period. reflexivity. Qed.
Theorem fib_even_iff n : fib n mod 2 = 0 <-> n mod 3 = 0.
Proof.
  rewrite fib_mod_two. pose proof (Nat.mod_upper_bound n 3 ltac:(lia)).
  remember (n mod 3) as r. do 3 (destruct r as [|r]; [cbv; lia|]). lia.
Qed.
Theorem fib_five_iff n : fib n mod 5 = 0 <-> n mod 5 = 0.
Proof.
  assert (idx : n mod 20 mod 5 = n mod 5).
  { pose proof (Nat.div_mod n 20 ltac:(lia)). remember (n / 20) as k.
    remember (n mod 20) as r. replace n with (r + k*4*5) by lia.
    rewrite Nat.Div0.mod_add. reflexivity. }
  rewrite fib_mod_five, <- idx.
  pose proof (Nat.mod_upper_bound n 20 ltac:(lia)). remember (n mod 20) as r.
  do 20 (destruct r as [|r]; [vm_compute; intuition discriminate|]). lia.
Qed.

Section Collision.
Context {A : Type} (eq_dec : forall x y : A, {x=y}+{x<>y}) (f : nat -> A).
Local Lemma collision_or_distinct (l : list nat) (unique : NoDup l) :
  NoDup (map f l) \/ exists i j, In i l /\ In j l /\ i <> j /\ f i = f j.
Proof.
  induction unique as [|a l fresh unique ih]; [left; constructor|].
  destruct (in_dec eq_dec (f a) (map f l)) as [overlap|apart].
  - apply in_map_iff in overlap as [j [same member]].
    right. exists a,j. repeat split; simpl; auto. intros ->. contradiction.
  - destruct ih as [clean|[i [j [hi [hj [diff same]]]]]].
    + left. constructor; assumption.
    + right. exists i,j. repeat split; simpl; auto.
Qed.
End Collision.

Definition state_eq (x y : pair) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma bounded_collision (d : nat) (f : nat -> pair)
 (bounds : forall i, fst (f i) < d /\ snd (f i) < d) :
 exists i j, i < j /\ j <= d*d /\ f i = f j.
Proof.
  pose (indices := seq 0 (S (d*d))).
  destruct (collision_or_distinct state_eq f indices (seq_NoDup _ _))
    as [clean|[i [j [hi [hj [diff same]]]]]].
  - exfalso.
    assert (inc : incl (map f indices) (list_prod (seq 0 d) (seq 0 d))).
    { intros x hx. apply in_map_iff in hx as [n [<- _]].
      specialize (bounds n). destruct (f n) as [a b]. cbn in bounds.
      apply in_prod; apply in_seq; lia. }
    assert (too_many : S (d*d) <= d*d).
    { transitivity (length (map f indices)).
      - unfold indices. now rewrite length_map, length_seq.
      - transitivity (length (list_prod (seq 0 d) (seq 0 d))).
        + exact (NoDup_incl_length clean inc).
        + rewrite length_prod, !length_seq. lia. }
    lia.
  - apply in_seq in hi, hj. destruct (lt_dec i j).
    + exists i,j; repeat split; auto; lia.
    + exists j,i; repeat split; auto; lia.
Qed.

Lemma cancel_residue d a b c : a<d -> b<d -> c<d ->
 (a+b) mod d=(c+b) mod d -> a=c.
Proof.
  intros ha hb hc h. apply (f_equal (fun x => (x+(d-b)) mod d)) in h.
  rewrite !Nat.Div0.add_mod_idemp_l in h.
  replace (a+b+(d-b)) with (a+1*d) in h by lia.
  replace (c+b+(d-b)) with (c+1*d) in h by lia.
  rewrite !Nat.Div0.mod_add, !Nat.mod_small in h by lia. exact h.
Qed.

Local Lemma cancel_step d (x y : pair) :
  fst x < d -> snd x < d -> fst y < d -> snd y < d ->
  step d x = step d y -> x = y.
Proof.
  destruct x as [a b], y as [c e]. intros ha hb hc he h.
  change ((b mod d,(a+b) mod d) = (e mod d,(c+e) mod d)) in h.
  injection h as hb' hs. cbn in ha,hb,hc,he.
  rewrite !Nat.mod_small in hb' by lia. subst e.
  f_equal. exact (cancel_residue d a b c ha hb hc hs).
Qed.

Theorem bounded_pair_return d (positive : 0 < d) (x : pair) :
  exists p, 0 < p /\ p <= d*d /\ orbit (step d) (residue d x) p = residue d x.
Proof.
  set (f := orbit (step d) (residue d x)).
  assert (bound : forall i, fst (f i) < d /\ snd (f i) < d).
  { intro i. unfold f. rewrite <- residue_orbit. unfold residue.
    split; cbn [fst snd]; apply Nat.mod_upper_bound; lia. }
  destruct (bounded_collision d f bound) as [i [j [before [small repeat_state]]]].
  set (p := j-i).
  assert (cancel : forall k, f k = f (k+p) -> f 0 = f p).
  { induction k; intro h; [exact h|]. apply IHk.
    apply (cancel_step d); try apply bound. exact h. }
  exists p. repeat split; try (unfold p; lia).
  symmetry. apply (cancel i). replace (i+p) with j by (unfold p; lia). exact repeat_state.
Qed.

Theorem positive_return d (positive : 0 < d) :
  exists p, 0 < p /\ p <= d*d /\ Nat.divide d (fib p).
Proof.
  destruct (bounded_pair_return d positive (0,1)) as [p [hp [bound ret]]].
  rewrite <- residue_orbit, fib_pair in ret. exists p. repeat split; try assumption.
  apply Nat.Lcm0.mod_divide. pose proof (f_equal fst ret) as h.
  change (fib p mod d = 0 mod d) in h. now rewrite Nat.Div0.mod_0_l in h.
Qed.

Theorem bounded_index_reduction d (positive : 0 < d) :
  exists p, 0 < p /\ p <= d*d /\ forall n, fib n mod d = fib (n mod p) mod d.
Proof.
  destruct (bounded_pair_return d positive (0,1)) as [p [hp [small ret]]].
  exists p. repeat split; try assumption. intro n. now apply fib_period.
Qed.

(* Construct a least positive witness using a decidable test and a bounded witness. *)
Local Lemma least_positive (P : nat -> Prop) (test : forall n, {P n}+{~P n}) b :
  (exists n, 0<n /\ n<=b /\ P n) ->
  exists r, 0<r /\ r<=b /\ P r /\ forall k, 0<k -> P k -> r<=k.
Proof.
  assert (search : forall m,
    (exists r, 0<r /\ r<=m /\ P r /\ forall k, 0<k -> P k -> r<=k) \/
    forall k, 0<k<=m -> ~P k).
  { induction m as [|m ih]; [right; intros; lia|].
    destruct ih as [[r [pos [small rest]]]|absent].
    - left. exists r. repeat split; intuition lia.
    - destruct (test (S m)) as [hit|miss].
      + left. exists (S m). repeat split; try lia; [exact hit|].
        intros k pos hk. destruct (le_dec k m); [exfalso; exact (absent k ltac:(lia) hk)|lia].
      + right. intros k bound hk. destruct (le_dec k m); [exact (absent k ltac:(lia) hk)|].
        replace k with (S m) in hk by lia. contradiction. }
  intros [p [pos [small hit]]]. destruct (search b) as [found|absent]; [exact found|].
  exfalso. exact (absent p ltac:(lia) hit).
Qed.

Theorem bounded_first_hit d (positive : 0 < d) :
  exists r, 0 < r /\ r <= d*d /\ Nat.divide d (fib r) /\
    forall k, 0 < k -> Nat.divide d (fib k) -> r <= k.
Proof.
  apply least_positive.
  - intro n. destruct (Nat.eq_dec (fib n mod d) 0) as [hit|miss];
      [left|right]; now rewrite <- Nat.Lcm0.mod_divide.
  - exact (positive_return d positive).
Qed.

Theorem return_iff_multiple {A : Type} (f : A -> A) x p
  (positive : 0<p) (hit : orbit f x p = x)
  (least : forall k, 0<k -> orbit f x k = x -> p<=k) n :
  orbit f x n = x <-> Nat.divide p n.
Proof.
  split.
  - intro h. rewrite (reduce_index f x p n hit) in h. apply Nat.Lcm0.mod_divide.
    pose proof (Nat.mod_upper_bound n p ltac:(lia)).
    destruct (Nat.eq_dec (n mod p) 0); [assumption|].
    specialize (least (n mod p) ltac:(lia) h). lia.
  - intros [k ->]. rewrite Nat.mul_comm. now apply return_multiple.
Qed.

Theorem bounded_exact_period d (positive : 0<d) (x : pair) :
  exists p, 0<p /\ p<=d*d /\ forall n,
    orbit (step d) (residue d x) n = residue d x <-> Nat.divide p n.
Proof.
  set (P := fun n => orbit (step d) (residue d x) n = residue d x).
  destruct (least_positive P (fun n => state_eq _ _) (d*d)
              (bounded_pair_return d positive x)) as [p [hp [small [hit least]]]].
  exists p. repeat split; try assumption; apply (return_iff_multiple _ _ p hp hit least).
Qed.

(* Return predicates and how they transfer between moduli. *)
Definition returns d x n := orbit (step d) (residue d x) n = residue d x.
Definition exact_period d x p :=
  0 < p /\ forall n, returns d x n <-> Nat.divide p n.

Local Lemma mod_eq_gap d a b (h : a <= b) :
  a mod d = b mod d <-> Nat.divide d (b-a).
Proof.
  split.
  - intro same. exists (b/d - a/d).
    pose proof (Nat.Div0.div_mod a d). pose proof (Nat.Div0.div_mod b d).
    pose proof (Nat.Div0.div_le_mono a b d h). nia.
  - intros [k gap]. replace b with (a+k*d) at 1 by lia.
    now rewrite Nat.Div0.mod_add.
Qed.

Local Lemma mod_eq_projects a b u v (divides : Nat.divide a b) :
  u mod b = v mod b -> u mod a = v mod a.
Proof.
  intro same. destruct (le_dec u v).
  - apply mod_eq_gap; [assumption|]. eapply Nat.divide_trans; [exact divides|].
    now apply mod_eq_gap.
  - symmetry. apply mod_eq_gap; [lia|]. eapply Nat.divide_trans; [exact divides|].
    apply mod_eq_gap; [lia|symmetry; assumption].
Qed.

Local Lemma mod_eq_lcm a b u v :
  u mod (Nat.lcm a b) = v mod (Nat.lcm a b) <->
  u mod a = v mod a /\ u mod b = v mod b.
Proof.
  split.
  - intro h; split; eapply mod_eq_projects; [apply Nat.divide_lcm_l|exact h|
      apply Nat.divide_lcm_r|exact h].
  - intros [ha hb]. destruct (le_dec u v).
    + apply mod_eq_gap; [assumption|]. apply Nat.lcm_least; now apply mod_eq_gap.
    + symmetry. apply mod_eq_gap; [lia|]. apply Nat.lcm_least;
        apply mod_eq_gap; [lia|symmetry; assumption|lia|symmetry; assumption].
Qed.

Theorem return_project a b x n (h : Nat.divide a b) : returns b x n -> returns a x n.
Proof.
  unfold returns. rewrite <- !residue_orbit. unfold residue.
  intro eq. injection eq as h0 h1. f_equal; now apply (mod_eq_projects _ _ _ _ h).
Qed.

Theorem return_lcm a b x n : returns (Nat.lcm a b) x n <-> returns a x n /\ returns b x n.
Proof.
  split.
  - intro h. split; eapply return_project; [apply Nat.divide_lcm_l|exact h|apply Nat.divide_lcm_r|exact h].
  - unfold returns. rewrite <- !residue_orbit. unfold residue.
    intros [ha hb]. injection ha as a0 a1. injection hb as b0 b1.
    f_equal; apply mod_eq_lcm; auto.
Qed.

Theorem exact_period_unique d x p q (hp : exact_period d x p) (hq : exact_period d x q) :
  p = q.
Proof.
  destruct hp as [_ hp], hq as [_ hq]. apply Nat.divide_antisym.
  - apply hp, hq, Nat.divide_refl.
  - apply hq, hp, Nat.divide_refl.
Qed.

Theorem exact_period_mono a b x p q (ab : Nat.divide a b)
 (hp : exact_period a x p) (hq : exact_period b x q) : Nat.divide p q.
Proof.
  destruct hp as [_ hp], hq as [_ hq]. apply hp, (return_project _ _ _ _ ab), hq, Nat.divide_refl.
Qed.

Theorem exact_period_lcm a b x p q (hp : exact_period a x p) (hq : exact_period b x q) :
  exact_period (Nat.lcm a b) x (Nat.lcm p q).
Proof.
  destruct hp as [pp hp], hq as [pq hq]. split.
  - destruct (Nat.eq_dec (Nat.lcm p q) 0) as [z|z]; [apply Nat.lcm_eq_0 in z; lia|lia].
  - intro n. rewrite return_lcm, hp, hq. split.
    + intros [a' b']. now apply Nat.lcm_least.
    + intro h; split; eapply Nat.divide_trans; [apply Nat.divide_lcm_l|exact h|apply Nat.divide_lcm_r|exact h].
Qed.

Definition returnsb d x n :=
  if state_eq (orbit (step d) (residue d x) n) (residue d x) then true else false.
Local Lemma returnsb_spec d x n : returnsb d x n = true <-> returns d x n.
Proof. unfold returnsb, returns. destruct (state_eq _ _); intuition discriminate. Qed.

Theorem exact_period_certificate d x p :
  exact_period d x p <->
  0<p /\ returns d x p /\ forallb (fun k => negb (returnsb d x k)) (seq 1 (p-1)) = true.
Proof.
  rewrite forallb_forall. split.
  - intros [pos hits]. split; [exact pos|]. split; [apply hits, Nat.divide_refl|].
    intros k inside. apply in_seq in inside. destruct (returnsb d x k) eqn:test; [|reflexivity].
    apply returnsb_spec, hits in test. assert (pk : 0<k) by lia. pose proof (Nat.divide_pos_le _ _ pk test). lia.
  - intros [pos [hit excluded]]. split; [exact pos|]. intro n. apply return_iff_multiple; try assumption.
    intros k pk hk. destruct (le_dec p k); [assumption|].
    assert (inside : In k (seq 1 (p-1))) by (apply in_seq; lia).
    specialize (excluded k inside). apply returnsb_spec in hk. rewrite hk in excluded. discriminate.
Qed.

Theorem pisano_two : exact_period 2 (0,1) 3.
Proof. apply exact_period_certificate. split; [lia|]. split; reflexivity. Qed.
Theorem pisano_three : exact_period 3 (0,1) 8.
Proof. apply exact_period_certificate. split; [lia|]. split; reflexivity. Qed.
Theorem pisano_four : exact_period 4 (0,1) 6.
Proof. apply exact_period_certificate. split; [lia|]. split; reflexivity. Qed.
Theorem pisano_five : exact_period 5 (0,1) 20.
Proof. apply exact_period_certificate. split; [lia|]. split; reflexivity. Qed.
Theorem pisano_six : exact_period 6 (0,1) 24.
Proof. exact (exact_period_lcm _ _ _ _ _ pisano_two pisano_three). Qed.
Theorem pisano_ten : exact_period 10 (0,1) 60.
Proof. exact (exact_period_lcm _ _ _ _ _ pisano_two pisano_five). Qed.
Theorem pisano_twelve : exact_period 12 (0,1) 24.
Proof. exact (exact_period_lcm _ _ _ _ _ pisano_four pisano_six). Qed.

(* A map commuting with one update commutes with every iterate. *)
Theorem orbit_commutes {A : Type} (f g : A -> A)
  (commute : forall y, f (g y) = g (f y)) x n :
  orbit f (g x) n = g (orbit f x n).
Proof. induction n as [|n ih]; [reflexivity|]. cbn [orbit]. now rewrite ih, commute. Qed.

Theorem return_advance_iff d x n : returns d (next x) n <-> returns d x n.
Proof.
  unfold returns. rewrite <- !residue_orbit, (orbit_commutes next next (fun _ => eq_refl)).
  set (y := orbit next x n).
  change (residue d (orbit next y 1) = residue d (orbit next x 1) <-> residue d y = residue d x).
  rewrite !residue_orbit. cbn [orbit]. split; [|intro h; now rewrite h].
  destruct d as [|d].
  - destruct x as [a b], y as [c e]. unfold step, residue, next. cbn [fst snd].
    rewrite !Nat.mod_0_r. intro h. injection h as hb hs. f_equal; lia.
  - apply cancel_step; unfold residue; cbn [fst snd]; apply Nat.mod_upper_bound; lia.
Qed.

Theorem exact_period_advance d x p : exact_period d (next x) p <-> exact_period d x p.
Proof.
  unfold exact_period. split; intros [pos hits]; split; [exact pos| |exact pos|];
    intro n; specialize (hits n); now rewrite return_advance_iff in *.
Qed.

(* The columns of this matrix are x and next x. *)
Definition seed_action (x y : pair) : pair :=
  (fst x*fst y + snd x*snd y, snd x*fst y + (fst x+snd x)*snd y).
Theorem seed_superposition x y n :
  orbit next (seed_action x y) n = seed_action x (orbit next y n).
Proof.
  apply orbit_commutes. intros [a b]. destruct x as [u v].
  unfold seed_action, next. cbn [fst snd]. f_equal; ring.
Qed.

Local Lemma seed_action_congr d x u v :
  residue d u = residue d v -> residue d (seed_action x u) = residue d (seed_action x v).
Proof.
  destruct x as [a b], u as [c e], v as [f g]. unfold seed_action, residue. cbn [fst snd].
  intro h. injection h as h0 h1.
  assert (plus_congr : forall i j k l, i mod d = j mod d -> k mod d = l mod d ->
            (i+k) mod d = (j+l) mod d).
  { intros i j k l hi hk. rewrite (Nat.Div0.add_mod i k), (Nat.Div0.add_mod j l), hi, hk. reflexivity. }
  assert (mul_congr : forall i j k l, i mod d = j mod d -> k mod d = l mod d ->
            (i*k) mod d = (j*l) mod d).
  { intros i j k l hi hk. rewrite (Nat.Div0.mul_mod i k), (Nat.Div0.mul_mod j l), hi, hk. reflexivity. }
  f_equal; apply plus_congr; apply mul_congr; congruence.
Qed.

Theorem return_seed_action d x y n : returns d y n -> returns d (seed_action x y) n.
Proof. unfold returns. rewrite <- !residue_orbit, seed_superposition. apply seed_action_congr. Qed.

Theorem fib_return_universal d n : returns d (0,1) n <-> forall x, returns d x n.
Proof.
  split; [|intro all; apply all]. intros hit x.
  apply return_advance_iff. pose proof (return_seed_action d x (0,1) n hit) as combined.
  assert (seed_action x (0,1) = next x).
  { destruct x. unfold seed_action, next. cbn [fst snd]. f_equal; lia. }
  now rewrite H in combined.
Qed.

Theorem seed_period_divides_pisano d x p q (hp : exact_period d (0,1) p)
  (hq : exact_period d x q) : Nat.divide q p.
Proof.
  apply (proj2 hq). apply (proj1 (fib_return_universal d p)).
  apply (proj2 hp), Nat.divide_refl.
Qed.

Theorem universal_return_times d p (hp : exact_period d (0,1) p) n :
  (forall x, returns d x n) <-> Nat.divide p n.
Proof. rewrite <- fib_return_universal. apply hp. Qed.

Theorem lucas_decimal_period : exact_period 10 (2,1) 12.
Proof. apply exact_period_certificate. split; [lia|]. split; reflexivity. Qed.

Theorem block_coefficients d p (hd : 1<d) (hit : returns d (0,1) p) :
  exists a b, orbit next (1,0) p=(1+d*a,d*b).
Proof.
  pose proof (proj1 (fib_return_universal d p) hit (1,0)) as h.
  unfold returns in h. rewrite <- residue_orbit in h.
  destruct (orbit next (1,0) p) as [x y]. unfold residue in h. injection h as hx hy.
  cbn [fst snd] in hx,hy. rewrite (Nat.mod_small 1 d hd) in hx.
  rewrite Nat.Div0.mod_0_l in hy. exists (x/d),(y/d).
  pose proof (Nat.Div0.div_mod x d). pose proof (Nat.Div0.div_mod y d). f_equal; lia.
Qed.

Theorem block_expansion d p a b (block : orbit next (1,0) p=(1+d*a,d*b)) k :
  exists r s, orbit next (1,0) (p*k)=(1+k*d*a+d*d*r,k*d*b+d*d*s).
Proof.
  induction k as [|k (r & s & eq)].
  - exists 0,0. rewrite Nat.mul_0_r. cbn [orbit]. f_equal; ring.
  - rewrite Nat.mul_succ_r, orbit_add, eq.
    set (x:=(1+k*d*a+d*d*r,k*d*b+d*d*s)).
    assert (id : seed_action x (1,0)=x) by (destruct x; unfold seed_action; cbn; f_equal; ring).
    rewrite <- id, seed_superposition, block.
    exists (r+a*(k*a+d*r)+b*(k*b+d*s)), (s+b*(k*a+d*r)+(a+b)*(k*b+d*s)).
    unfold seed_action,x. cbn [fst snd]. f_equal; ring.
Qed.
Theorem return_lift d t p (hd : 1<d) (factor : Nat.divide t d) (hit : returns d (0,1) p) :
  returns (d*t) (0,1) (p*t).
Proof.
  destruct (block_coefficients d p hd hit) as (a & b & block).
  destruct (block_expansion d p a b block t) as (r & s & eq). destruct factor as [c hc].
  apply (proj2 (return_advance_iff (d*t) (1,0) (p*t))).
  unfold returns. rewrite <- residue_orbit, eq. unfold residue. cbn [fst snd].
  replace (1+t*d*a+d*d*r) with (1+(a+c*r)*(d*t)) by (rewrite hc; ring).
  replace (t*d*b+d*d*s) with (0+(b+c*s)*(d*t)) by (rewrite hc; ring).
  now rewrite !Nat.Div0.mod_add.
Qed.
Theorem return_lift_power d t p (hd : 1<d) (ht : 0<t) (factor : Nat.divide t d)
  (hit : returns d (0,1) p) j : returns (d*t^j) (0,1) (p*t^j).
Proof.
  induction j as [|j ih].
  - now rewrite Nat.pow_0_r, !Nat.mul_1_r.
  - rewrite Nat.pow_succ_r' by lia. rewrite (Nat.mul_comm t (t^j)), !Nat.mul_assoc.
    apply return_lift; [pose proof (Nat.pow_nonzero t j ltac:(lia)); nia | now apply Nat.divide_mul_l | exact ih].
Qed.
Theorem period_lift_bounds d t p q (hd : 1<d) (factor : Nat.divide t d)
  (small : exact_period d (0,1) p) (large : exact_period (d*t) (0,1) q) :
  Nat.divide p q /\ Nat.divide q (p*t).
Proof.
  split.
  - apply (exact_period_mono d (d*t) (0,1) p q); [apply Nat.divide_factor_l|exact small|exact large].
  - apply (proj2 large), return_lift; try assumption. apply (proj2 small), Nat.divide_refl.
Qed.
Definition prime_factor t := 1<t /\ forall k, Nat.divide k t -> k=1 \/ k=t.
Theorem prime_period_lift d t p q (hd : 1<d) (prime : prime_factor t) (factor : Nat.divide t d)
  (small : exact_period d (0,1) p) (large : exact_period (d*t) (0,1) q) : q=p \/ q=p*t.
Proof.
  destruct (period_lift_bounds d t p q hd factor small large) as [[k hk] [w hw]].
  assert (pos : 0<p) by apply small. assert (eq : t=w*k) by nia.
  assert (div : Nat.divide k t) by (exists w; exact eq).
  destruct (proj2 prime k div); subst k; [left|right]; nia.
Qed.
Theorem prime_lift_test d t p (hd : 1<d) (prime : prime_factor t) (factor : Nat.divide t d)
  (small : exact_period d (0,1) p) (miss : ~returns (d*t) (0,1) p) :
  exact_period (d*t) (0,1) (p*t).
Proof.
  destruct (bounded_exact_period (d*t) ltac:(destruct prime; nia) (0,1)) as (q & pos & bound & hits).
  assert (large : exact_period (d*t) (0,1) q) by (split; assumption).
  destruct (prime_period_lift d t p q hd prime factor small large) as [same|lifted]; [subst q|now rewrite <- lifted].
  exfalso. apply miss, (proj2 large), Nat.divide_refl.
Qed.
Theorem pisano_eight : exact_period 8 (0,1) 12.
Proof.
  apply (prime_lift_test 4 2 6); try exact pisano_four.
  - lia.
  - split; [lia|]. intros k h. pose proof (Nat.divide_pos_le _ _ ltac:(exact (Nat.lt_0_succ 1)) h).
    apply Nat.Lcm0.mod_divide in h. destruct k as [|[|[|k]]]; cbn in *; lia.
  - exists 2. reflexivity.
  - discriminate.
Qed.
Local Lemma prime_factor_five : prime_factor 5.
Proof.
  split; [lia|]. intros k h. pose proof (Nat.divide_pos_le _ _ ltac:(exact (Nat.lt_0_succ 4)) h).
    apply Nat.Lcm0.mod_divide in h. destruct k as [|[|[|[|[|[|k]]]]]]; cbn in *; lia.
Qed.
Theorem pisano_twenty_five : exact_period 25 (0,1) 100.
Proof.
  apply (prime_lift_test 5 5 20); try exact pisano_five.
  - lia.
  - exact prime_factor_five.
  - apply Nat.divide_refl.
  - discriminate.
Qed.
Theorem pisano_hundred : exact_period 100 (0,1) 300.
Proof. exact (exact_period_lcm _ _ _ _ _ pisano_four pisano_twenty_five). Qed.

Theorem pisano_one_twenty_five : exact_period 125 (0,1) 500.
Proof.
  apply (prime_lift_test 25 5 100); try exact pisano_twenty_five; try exact prime_factor_five.
  - lia.
  - exists 5. reflexivity.
  - intro h. apply returnsb_spec in h. vm_compute in h. discriminate.
Qed.
Theorem pisano_thousand : exact_period 1000 (0,1) 1500.
Proof. exact (exact_period_lcm _ _ _ _ _ pisano_eight pisano_one_twenty_five). Qed.
Theorem decimal_power_return j : returns (1000*10^j) (0,1) (1500*10^j).
Proof.
  apply return_lift_power; try lia.
  - exists 100. reflexivity.
  - apply (proj2 pisano_thousand), Nat.divide_refl.
Qed.
Theorem decimal_index_reduction n j :
  fib n mod (1000*10^j)=fib (n mod (1500*10^j)) mod (1000*10^j).
Proof. apply fib_period, decimal_power_return. Qed.

Theorem period_retained_iff a b p x (factor : Nat.divide a b) (old : exact_period a x p) :
  exact_period b x p <-> returns b x p.
Proof.
  split; [intros [_ hits]; apply hits, Nat.divide_refl|].
  intro hit. split; [apply old|]. intro n. split.
  - intro hn. apply (proj2 old), (return_project a b x n factor), hn.
  - intros [k ->]. rewrite Nat.mul_comm. now apply return_multiple.
Qed.
Theorem prime_lift_decision d t p (hd : 1<d) (prime : prime_factor t) (factor : Nat.divide t d)
  (old : exact_period d (0,1) p) :
  exact_period (d*t) (0,1) (if returnsb (d*t) (0,1) p then p else p*t).
Proof.
  destruct (returnsb (d*t) (0,1) p) eqn:test.
  - apply (period_retained_iff d _ _ _ (Nat.divide_factor_l d t) old), returnsb_spec, test.
  - apply prime_lift_test; try assumption. intro hit. apply returnsb_spec in hit. congruence.
Qed.

Definition scale_pair s (x : pair) : pair := (s*fst x,s*snd x).
Theorem scale_orbit s x n : orbit next (scale_pair s x) n=scale_pair s (orbit next x n).
Proof. apply orbit_commutes. intros [a b]. unfold next,scale_pair; cbn; f_equal; ring. Qed.

Local Lemma fib_step n : fib (S (S n))=fib n+fib (S n).
Proof. unfold fib. cbn [fibs]. destruct (fibs n); reflexivity. Qed.
Local Definition positive_cassini n := fib (S n)^2=fib n*fib (S (S n))+1.
Local Definition negative_cassini n := fib n*fib (S (S n))=fib (S n)^2+1.
Local Lemma cassini_flip n : (positive_cassini n -> negative_cassini (S n)) /\
  (negative_cassini n -> positive_cassini (S n)).
Proof.
  unfold positive_cassini,negative_cassini. rewrite (fib_step (S n)), (fib_step n).
  generalize (fib n) (fib (S n)). intros x y. split; intro h; cbn [Nat.pow] in h |- *; nia.
Qed.
Theorem cassini_even_odd k :
  fib (S (2*k))^2=fib (2*k)*fib (S (S (2*k)))+1 /\
  fib (S (2*k))*fib (S (S (S (2*k))))=fib (S (S (2*k)))^2+1.
Proof.
  change (positive_cassini (2*k) /\ negative_cassini (S (2*k))).
  induction k as [|k [pos neg]]; [split; reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia.
  pose proof (proj2 (cassini_flip _) neg) as pos'.
  split; [exact pos'|exact (proj1 (cassini_flip _) pos')].
Qed.
Theorem cassini_unit n :
  fib (S n)^2=fib n*fib (S (S n))+1 \/ fib n*fib (S (S n))=fib (S n)^2+1.
Proof.
  change (positive_cassini n \/ negative_cassini n).
  induction n as [|n [p|m]]; [left; reflexivity|right; apply (proj1 (cassini_flip n)), p|
    left; apply (proj2 (cassini_flip n)), m].
Qed.
Theorem zero_fourth_power d r (hit : Nat.divide d (fib r)) : fib (S r)^4 mod d=1 mod d.
Proof.
  set (x:=fib r*fib (S (S r))). set (y:=fib (S r)).
  pose proof (cassini_unit r) as cass. fold x y in cass.
  assert (eq : y^4+x*x=1+2*y^2*x).
  { destruct cass as [h|h].
    - replace (y^4) with ((y^2)^2) by (cbn [Nat.pow]; ring). rewrite h; cbn [Nat.pow]; ring.
    - rewrite h. cbn [Nat.pow]; ring. }
  destruct hit as [w hw]. assert (hx : x=w*fib (S (S r))*d) by (unfold x; rewrite hw at 1; ring).
  apply (f_equal (fun z => z mod d)) in eq. cbn beta in eq.
  replace (x*x) with ((x*(w*fib (S (S r))))*d) in eq by (rewrite hx; ring).
  replace (2*y^2*x) with ((2*y^2*(w*fib (S (S r))))*d) in eq by (rewrite hx; ring).
  now rewrite !Nat.Div0.mod_add in eq.
Qed.
Theorem zero_shift d r n (hit : Nat.divide d (fib r)) :
  residue d (orbit next (0,1) (r+n))=residue d (scale_pair (fib (S r)) (orbit next (0,1) n)).
Proof.
  assert (start : residue d (orbit next (0,1) r)=residue d (scale_pair (fib (S r)) (0,1))).
  { rewrite fib_pair. unfold residue,scale_pair. cbn [fst snd].
    rewrite Nat.mul_0_r,Nat.mul_1_r,Nat.Div0.mod_0_l. f_equal. now apply Nat.Lcm0.mod_divide. }
  rewrite orbit_add, <- scale_orbit.
  now rewrite (residue_orbit d n (orbit next (0,1) r)), (residue_orbit d n (scale_pair (fib (S r)) (0,1))), start.
Qed.
Local Lemma scale_congr d s x y : residue d x=residue d y ->
  residue d (scale_pair s x)=residue d (scale_pair s y).
Proof.
  destruct x as [a b], y as [c e]. unfold residue,scale_pair; cbn [fst snd].
  intro eq. injection eq as l h. f_equal;
    [rewrite (Nat.Div0.mul_mod s a), (Nat.Div0.mul_mod s c), l |
     rewrite (Nat.Div0.mul_mod s b), (Nat.Div0.mul_mod s e), h]; reflexivity.
Qed.
Theorem zero_multiple_state d r k (hit : Nat.divide d (fib r)) :
  residue d (orbit next (0,1) (r*k))=residue d (0,fib (S r)^k).
Proof.
  induction k as [|k ih]; [rewrite Nat.mul_0_r; reflexivity|].
  rewrite Nat.mul_succ_r, (Nat.add_comm (r*k) r), zero_shift by exact hit.
  rewrite (scale_congr d (fib (S r)) _ _ ih).
  unfold scale_pair. cbn [fst snd]. now rewrite Nat.mul_0_r,Nat.pow_succ_r'.
Qed.
Theorem zero_block_return d r k (hit : Nat.divide d (fib r)) :
  returns d (0,1) (r*k) <-> fib (S r)^k mod d=1 mod d.
Proof. unfold returns. rewrite <- residue_orbit, zero_multiple_state by exact hit.
  unfold residue; cbn [fst snd]. split; congruence.
Qed.
Theorem four_blocks_return d r (hit : Nat.divide d (fib r)) : returns d (0,1) (r*4).
Proof. apply (zero_block_return _ _ _ hit), zero_fourth_power, hit. Qed.

Definition first_hit d r := 0<r /\ Nat.divide d (fib r) /\ forall k, 0<k -> Nat.divide d (fib k) -> r<=k.
Theorem rank_divides_return d r p (first : first_hit d r) (ret : returns d (0,1) p) : Nat.divide r p.
Proof.
  destruct first as [pos [hit least]]. apply Nat.Lcm0.mod_divide.
  destruct (Nat.eq_dec (p mod r) 0) as [zero|nz]; [exact zero|].
  set (k:=r-p mod r). pose proof (Nat.mod_upper_bound p r ltac:(lia)) as bound.
  assert (eq : p+k=r*(p/r+1)) by (unfold k; pose proof (Nat.Div0.div_mod p r); nia).
  pose proof (return_shift _ _ _ k ret) as shift. rewrite <- !residue_orbit, eq, zero_multiple_state, fib_pair in shift by exact hit.
  apply (f_equal fst) in shift. unfold residue in shift. cbn [fst snd] in shift. rewrite Nat.Div0.mod_0_l in shift.
  assert (dk : Nat.divide d (fib k)) by (apply Nat.Lcm0.mod_divide; symmetry; exact shift).
  specialize (least k ltac:(unfold k;lia) dk). unfold k in least. lia.
Qed.
Theorem rank_period_options d r p (first : first_hit d r) (period : exact_period d (0,1) p) :
  p=r \/ p=r*2 \/ p=r*4.
Proof.
  destruct (rank_divides_return d r p first (proj2 (proj2 period p) (Nat.divide_refl _))) as [q eq].
  pose proof (proj1 (proj2 period _) (four_blocks_return _ _ (proj1 (proj2 first)))) as [w hw].
  assert (pos : 0<r) by apply first. assert (prod : 4=w*q) by nia.
  assert (div : Nat.divide q 4) by (exists w; exact prod).
  pose proof (Nat.divide_pos_le _ _ ltac:(exact (Nat.lt_0_succ 3)) div).
  apply Nat.Lcm0.mod_divide in div. destruct q as [|[|[|[|[|q]]]]]; cbn in *; lia.
Qed.
Theorem rank_period_decision d r p (first : first_hit d r) (period : exact_period d (0,1) p) :
  p=if returnsb d (0,1) r then r else if returnsb d (0,1) (r*2) then r*2 else r*4.
Proof.
  pose proof (rank_period_options d r p first period) as opts. assert (pos : 0<r) by apply first.
  assert (self : returnsb d (0,1) p=true) by (apply returnsb_spec, (proj2 period), Nat.divide_refl).
  destruct (returnsb d (0,1) r) eqn:a.
  - apply returnsb_spec, (proj2 period) in a. pose proof (Nat.divide_pos_le _ _ pos a). lia.
  - destruct (returnsb d (0,1) (r*2)) eqn:b.
    + apply returnsb_spec, (proj2 period) in b. assert (pos2 : 0<r*2) by lia. pose proof (Nat.divide_pos_le _ _ pos2 b).
      assert (p<>r) by congruence. lia.
    + destruct opts as [h|[h|h]]; congruence.
Qed.

Theorem period_from_rank d r (hd : 0<d) (first : first_hit d r) :
  exact_period d (0,1) (if returnsb d (0,1) r then r else if returnsb d (0,1) (r*2) then r*2 else r*4).
Proof.
  destruct (bounded_exact_period d hd (0,1)) as (p & hp & bound & hits).
  assert (per : exact_period d (0,1) p) by (split; assumption).
  now rewrite <- (rank_period_decision d r p first per).
Qed.
Theorem return_from_rank d r (first : first_hit d r) n :
  returns d (0,1) n <-> Nat.divide r n /\ fib (S r)^(n/r) mod d=1 mod d.
Proof.
  assert (pos : 0<r) by apply first. assert (hit : Nat.divide d (fib r)) by apply first.
  split.
  - intro h. pose proof (rank_divides_return d r n first h) as div. split; [exact div|].
    destruct div as [k ->]. rewrite Nat.div_mul by lia. rewrite Nat.mul_comm in h.
    now apply (zero_block_return d r k hit).
  - intros [[k ->] h]. rewrite Nat.div_mul in h by lia. rewrite Nat.mul_comm.
    now apply (zero_block_return d r k hit).
Qed.
Theorem even_hit_double_return d k (hit : Nat.divide d (fib (2*k))) : returns d (0,1) ((2*k)*2).
Proof.
  apply (zero_block_return d (2*k) 2 hit). rewrite (proj1 (cassini_even_odd k)).
  destruct hit as [w eq]. replace (fib (2*k)*fib (S (S (2*k)))+1)
    with (1+(w*fib (S (S (2*k))))*d) by (rewrite eq; ring).
  apply Nat.Div0.mod_add.
Qed.
Theorem odd_hit_double_obstruction d k (hit : Nat.divide d (fib (S (2*k))))
  (ret : returns d (0,1) (S (2*k)*2)) : Nat.divide d 2.
Proof.
  apply (zero_block_return _ _ _ hit) in ret.
  pose proof (proj2 (cassini_even_odd k)) as cass.
  assert (z : (fib (S (S (2*k)))^2+1) mod d=0).
  { rewrite <- cass. apply Nat.Lcm0.mod_divide, Nat.divide_mul_l, hit. }
  rewrite (Nat.Div0.add_mod _ _ d), ret, <- Nat.Div0.add_mod in z.
  apply Nat.Lcm0.mod_divide, z.
Qed.
Theorem odd_rank_period d k p (hd : 2<d) (first : first_hit d (S (2*k)))
  (period : exact_period d (0,1) p) : p=S (2*k)*4.
Proof.
  assert (miss : ~returns d (0,1) (S (2*k)*2)).
  { intro h. pose proof (odd_hit_double_obstruction d k (proj1 (proj2 first)) h) as dvd.
    pose proof (Nat.divide_pos_le _ _ (Nat.lt_0_succ 1) dvd). lia. }
  destruct (rank_period_options _ _ _ first period) as [eq|[eq|eq]]; [| |exact eq];
    exfalso; apply miss, (proj2 period); rewrite eq; [apply Nat.divide_factor_l|apply Nat.divide_refl].
Qed.

Theorem period_from_multiplier d r (hd : 0<d) (first : first_hit d r) :
  exact_period d (0,1) (if Nat.eqb (fib (S r) mod d) (1 mod d) then r
    else if Nat.eqb (fib (S r)^2 mod d) (1 mod d) then r*2 else r*4).
Proof.
  assert (hit : Nat.divide d (fib r)) by apply first.
  assert (test : forall k, returnsb d (0,1) (r*k) = Nat.eqb (fib (S r)^k mod d) (1 mod d)).
  { intro k. destruct (returnsb d (0,1) (r*k)) eqn:h, (Nat.eqb _ _) eqn:e; try reflexivity.
    - apply returnsb_spec, (zero_block_return _ _ _ hit) in h. apply Nat.eqb_neq in e. contradiction.
    - apply Nat.eqb_eq, (zero_block_return _ _ _ hit), returnsb_spec in e. congruence. }
  pose proof (test 1) as one. rewrite Nat.mul_1_r,Nat.pow_1_r in one.
  pose proof (period_from_rank _ _ hd first) as per. now rewrite one, test in per.
Qed.
Theorem bounded_rank_period d (hd : 0<d) :
  exists r p, first_hit d r /\ exact_period d (0,1) p /\ r<=d*d /\ p<=d*d /\ (p=r \/ p=r*2 \/ p=r*4).
Proof.
  destruct (bounded_first_hit _ hd) as (r & hr & rb & hit & least).
  destruct (bounded_exact_period _ hd (0,1)) as (p & hp & pb & hits).
  assert (first : first_hit d r) by (split; [exact hr|now split]).
  assert (period : exact_period d (0,1) p) by (now split).
  exists r,p. split; [exact first|]. split; [exact period|].
  split; [exact rb|]. split; [exact pb|now apply (rank_period_options d)].
Qed.


Local Lemma seed_factor g z : Nat.divide g z -> z=g*(z/g).
Proof. intro h. apply Nat.Div0.div_exact, Nat.Lcm0.mod_divide; exact h. Qed.

Local Lemma seed_scaled_divides d s z (hd : 0<d) :
  Nat.divide d (s*z) <-> Nat.divide (d/Nat.gcd d s) z.
Proof.
  set (g:=Nat.gcd d s). assert (nz : g<>0) by
    (intro h; apply Nat.gcd_eq_0_l in h; lia).
  pose proof (seed_factor _ _ (Nat.gcd_divide_l d s)) as df.
  pose proof (seed_factor _ _ (Nat.gcd_divide_r d s)) as sf.
  fold g in df,sf.
  replace (s*z) with (g*((s/g)*z)) by nia.
  rewrite df at 1. rewrite Nat.mul_divide_cancel_l by exact nz.
  split; [intro h; eapply Nat.gauss; [exact h|now apply Nat.gcd_div_gcd]|].
  intros [k eq]. exists ((s/g)*k). nia.
Qed.

Local Lemma seed_scaled_mod d s a b (hd : 0<d) :
  (s*a) mod d = (s*b) mod d <-> a mod (d/Nat.gcd d s)=b mod (d/Nat.gcd d s).
Proof.
  assert (ordered : forall u v, u<=v ->
    ((s*u) mod d = (s*v) mod d <-> u mod (d/Nat.gcd d s)=v mod (d/Nat.gcd d s))).
  { intros u v h. rewrite !mod_eq_gap by nia. rewrite <- Nat.mul_sub_distr_l.
    apply seed_scaled_divides; assumption. }
  destruct (le_dec a b); [now apply ordered|]. specialize (ordered b a ltac:(lia)) as [fw bw].
  split; intro eq; symmetry; [apply fw|apply bw]; now symmetry.
Qed.

Theorem return_scaled_seed d s x n (hd : 0<d) :
  returns d (scale_pair s x) n <-> returns (d/Nat.gcd d s) x n.
Proof.
  unfold returns. rewrite <- !residue_orbit, scale_orbit.
  unfold residue,scale_pair; cbn [fst snd]. split; intro eq; injection eq as u v; f_equal;
    apply (seed_scaled_mod d s _ _ hd); assumption.
Qed.

Theorem exact_period_scaled_seed d s x p (hd : 0<d) :
  exact_period d (scale_pair s x) p <-> exact_period (d/Nat.gcd d s) x p.
Proof. unfold exact_period. setoid_rewrite (return_scaled_seed d s x _ hd). reflexivity. Qed.

Theorem exact_period_scaled_fibonacci d s p (hd : 0<d) :
  exact_period d (0,s) p <-> exact_period (d/Nat.gcd d s) (0,1) p.
Proof. pose proof (exact_period_scaled_seed d s (0,1) p hd) as h.
  unfold scale_pair in h; cbn [fst snd] in h. now rewrite Nat.mul_0_r,Nat.mul_1_r in h. Qed.

Theorem exact_period_primitive_seed d a b p (hd : 0<d) :
  exact_period d (a,b) p <->
  exact_period (d/Nat.gcd d (Nat.gcd a b)) (a/Nat.gcd a b,b/Nat.gcd a b) p.
Proof.
  pose proof (exact_period_scaled_seed d (Nat.gcd a b) (a/Nat.gcd a b,b/Nat.gcd a b) p hd) as h.
  unfold scale_pair in h; cbn [fst snd] in h.
  now rewrite <- (seed_factor _ _ (Nat.gcd_divide_l a b)), <- (seed_factor _ _ (Nat.gcd_divide_r a b)) in h.
Qed.

Theorem scaled_fibonacci_period_spectrum d p (hd : 0<d) :
  (exists s, exact_period d (0,s) p) <->
  exists m, Nat.divide m d /\ exact_period m (0,1) p.
Proof.
  split.
  - intros [s h]. exists (d/Nat.gcd d s). split.
    + exists (Nat.gcd d s). now apply seed_factor, Nat.gcd_divide_l.
    + now apply (exact_period_scaled_fibonacci d s p hd).
  - intros [m [[s eq] h]]. exists s. apply (exact_period_scaled_fibonacci d s p hd).
    assert (g : Nat.gcd d s=s) by (apply Nat.gcd_unique; try apply Nat.divide_refl;
       [exists m; nia|intros; assumption]).
    rewrite g,eq,Nat.mul_comm,Nat.div_mul by nia. exact h.
Qed.


Theorem lucas_return_reduced d n (hd : 0<d) (hit : returns d (2,1) n) :
  returns (d/Nat.gcd d 5) (0,1) n.
Proof.
  apply (proj1 (return_scaled_seed d 5 (0,1) n hd)), return_advance_iff.
  exact (return_seed_action d (2,1) (2,1) n hit).
Qed.

Theorem lucas_return_coprime_five d n (hd : 0<d) (cop : Nat.gcd d 5=1) :
  returns d (2,1) n <-> returns d (0,1) n.
Proof.
  split; intro h.
  - pose proof (lucas_return_reduced d n hd h) as r. now rewrite cop,Nat.div_1_r in r.
  - now apply (proj1 (fib_return_universal d n)).
Qed.

Theorem lucas_period_coprime_five d p (hd : 0<d) (cop : Nat.gcd d 5=1) :
  exact_period d (2,1) p <-> exact_period d (0,1) p.
Proof. unfold exact_period. setoid_rewrite (lucas_return_coprime_five d _ hd cop). reflexivity. Qed.

Theorem lucas_period_bounds d p q t (hd : 0<d)
  (small : exact_period (d/Nat.gcd d 5) (0,1) p)
  (luc : exact_period d (2,1) q) (large : exact_period d (0,1) t) :
  Nat.divide p q /\ Nat.divide q t.
Proof.
  split.
  - apply (proj2 small), lucas_return_reduced; [exact hd|]. apply (proj2 luc), Nat.divide_refl.
  - exact (seed_period_divides_pisano d (2,1) t q large luc).
Qed.

Theorem lucas_period_five : exact_period 5 (2,1) 4.
Proof. apply exact_period_certificate. split; [lia|]. split; reflexivity. Qed.

Definition seed_sum (x y : pair) : pair := (fst x+fst y,snd x+snd y).

Theorem seed_sum_orbit x y n :
  orbit next (seed_sum x y) n=seed_sum (orbit next x n) (orbit next y n).
Proof.
  induction n; [reflexivity|]. cbn [orbit]. rewrite IHn.
  unfold next,seed_sum; cbn [fst snd]. f_equal; lia.
Qed.

Local Lemma seed_cancel_mod d u v c e (hc : c mod d=e mod d) :
  (u+c) mod d=(v+e) mod d <-> u mod d=v mod d.
Proof.
  destruct d as [|d]; [rewrite !Nat.mod_0_r in *; lia|].
  rewrite (Nat.Div0.add_mod u c), (Nat.Div0.add_mod v e), hc.
  split; [apply cancel_residue; apply Nat.mod_upper_bound; lia|intro h; now rewrite h].
Qed.

Theorem return_seed_sum_cancel d x y n (hy : returns d y n) :
  returns d (seed_sum x y) n <-> returns d x n.
Proof.
  unfold returns in *. rewrite <- !residue_orbit,seed_sum_orbit. rewrite <- residue_orbit in hy.
  unfold residue,seed_sum in *; cbn [fst snd] in *. injection hy as a b.
  split; intro h; injection h as u v; f_equal;
    first [apply (seed_cancel_mod _ _ _ _ _ a); assumption |apply (seed_cancel_mod _ _ _ _ _ b); assumption].
Qed.

Definition seed_det a b := (a*(a+b)-b*b)+(b*b-a*(a+b)).

Theorem seed_determinant_advance a b : seed_det b (a+b)=seed_det a b.
Proof.
  unfold seed_det. assert (b*(b+(a+b))+a*(a+b)=(a+b)*(a+b)+b*b) by ring. lia.
Qed.

Theorem seed_determinant_orbit x n :
  seed_det (fst (orbit next x n)) (snd (orbit next x n))=seed_det (fst x) (snd x).
Proof.
  induction n; [reflexivity|]. cbn [orbit]. unfold next; cbn [fst snd].
  now rewrite seed_determinant_advance.
Qed.

Local Lemma seed_gap d n u v z (le : u<=v) (hu : returns d (u,z) n)
    (hv : returns d (v,z) n) : returns d (v-u,0) n.
Proof.
  apply (proj1 (return_seed_sum_cancel d (v-u,0) (u,z) n hu)).
  unfold seed_sum; cbn [fst snd]. replace (v-u+u) with v by lia. exact hv.
Qed.

Theorem seed_return_reduced d a b n (hd : 0<d) (hit : returns d (a,b) n) :
  returns (d/Nat.gcd d (seed_det a b)) (0,1) n.
Proof.
  pose proof (return_seed_action d (a+b,0) (a,b) n hit) as l.
  pose proof (return_seed_action d (0,b) (a,b) n hit) as r.
  unfold seed_action in l,r; cbn [fst snd] in l,r.
  replace ((a+b)*a+0*b) with (a*(a+b)) in l by ring.
  replace (0*a+(a+b+0)*b) with ((a+b)*b) in l by ring.
  replace (0*a+b*b) with (b*b) in r by ring.
  replace (b*a+(0+b)*b) with ((a+b)*b) in r by ring.
  assert (gap : returns d (seed_det a b,0) n).
  { unfold seed_det. destruct (le_dec (a*(a+b)) (b*b)) as [le|gt].
    - replace (a*(a+b)-b*b) with 0 by lia. exact (seed_gap d n _ _ _ le l r).
    - replace (b*b-a*(a+b)) with 0 by lia. rewrite Nat.add_0_r.
      assert (le : b*b<=a*(a+b)) by lia. exact (seed_gap d n _ _ _ le r l). }
  apply (proj1 (return_scaled_seed d (seed_det a b) (0,1) n hd)).
  pose proof (proj2 (return_advance_iff d _ n) gap) as move.
  unfold next in move. unfold scale_pair; cbn [fst snd] in *.
  rewrite Nat.mul_0_r,Nat.mul_1_r. now rewrite Nat.add_0_r in move.
Qed.

Theorem seed_return_coprime_determinant d a b n (hd : 0<d) (cop : Nat.gcd d (seed_det a b)=1) :
  returns d (a,b) n <-> returns d (0,1) n.
Proof. split; intro h.
  - pose proof (seed_return_reduced d a b n hd h) as r. now rewrite cop,Nat.div_1_r in r.
  - now apply (proj1 (fib_return_universal d n)).
Qed.

Theorem seed_period_coprime_determinant d a b p (hd : 0<d) (cop : Nat.gcd d (seed_det a b)=1) :
  exact_period d (a,b) p <-> exact_period d (0,1) p.
Proof.
  unfold exact_period. setoid_rewrite (seed_return_coprime_determinant d a b _ hd cop). reflexivity.
Qed.

Theorem seed_period_determinant_bounds d a b p q t (hd : 0<d)
    (small : exact_period (d/Nat.gcd d (seed_det a b)) (0,1) p)
    (seed : exact_period d (a,b) q) (large : exact_period d (0,1) t) :
    Nat.divide p q /\ Nat.divide q t.
Proof.
  split; [apply (proj2 small),seed_return_reduced; [exact hd|apply (proj2 seed),Nat.divide_refl]|
    exact (seed_period_divides_pisano d (a,b) t q large seed)].
Qed.

Theorem seed_root_determinant d s :
  Nat.divide d (seed_det 1 s) <-> (s*s) mod d=(1+s) mod d.
Proof.
  unfold seed_det. rewrite Nat.mul_1_l.
  destruct (le_dec (s*s) (1+s)) as [le|gt].
  - replace (s*s-(1+s)) with 0 by lia. rewrite Nat.add_0_r. symmetry; now apply mod_eq_gap.
  - replace (1+s-s*s) with 0 by lia. rewrite Nat.add_0_l.
    assert (le : 1+s<=s*s) by lia. rewrite <- (mod_eq_gap d (1+s) (s*s) le). intuition congruence.
Qed.

Local Lemma seed_mul_congr d a b c (h : a mod d=b mod d) :
  (c*a) mod d=(c*b) mod d.
Proof. rewrite (Nat.Div0.mul_mod c a), (Nat.Div0.mul_mod c b),h. reflexivity. Qed.

Theorem geometric_seed_orbit d s (root : (s*s) mod d=(1+s) mod d) n :
  orbit (step d) (residue d (1,s)) n=residue d (s^n,s^(S n)).
Proof.
  induction n; [cbn [orbit Nat.pow]; now rewrite Nat.mul_1_r|].
  cbn [orbit]. rewrite IHn. unfold step,next,residue; cbn [fst snd].
  rewrite Nat.Div0.mod_mod, <- Nat.Div0.add_mod. f_equal.
  pose proof (seed_mul_congr d _ _ (s^n) (eq_sym root)) as h.
  replace (s^n*(1+s)) with (s^n+s^(S n)) in h by (cbn [Nat.pow]; ring).
  replace (s^n*(s*s)) with (s^(S (S n))) in h by (cbn [Nat.pow]; ring). exact h.
Qed.

Theorem geometric_seed_return d s (root : (s*s) mod d=(1+s) mod d) n :
  returns d (1,s) n <-> (s^n) mod d=1 mod d.
Proof.
  unfold returns. rewrite geometric_seed_orbit by exact root. unfold residue; cbn [fst snd].
  split; [intro eq; now injection eq|]. intro h. f_equal; [exact h|].
  pose proof (seed_mul_congr d _ _ s h) as prod. now rewrite Nat.mul_1_r in prod.
Qed.

Theorem geometric_seed_period d s (root : (s*s) mod d=(1+s) mod d) p :
  exact_period d (1,s) p <-> 0<p /\ (s^p) mod d=1 mod d /\
    forall k, 0<k -> (s^k) mod d=1 mod d -> p<=k.
Proof.
  split.
  - intros [hp hits]. split; [exact hp|]. split.
    + apply (geometric_seed_return d s root),hits,Nat.divide_refl.
    + intros k hk h. apply Nat.divide_pos_le; [exact hk|]. apply hits,(geometric_seed_return d s root); exact h.
  - intros [hp [hit least]]. split; [exact hp|]. intro n.
    apply return_iff_multiple; [exact hp|apply (geometric_seed_return d s root); exact hit|].
    intros k hk ret. apply least; [exact hk|now apply (geometric_seed_return d s root)].
Qed.

Theorem prime_seed_return_test d s n (prime : prime_factor d) :
  returns d (1,s) n <-> if Nat.eqb ((s*s) mod d) ((1+s) mod d)
    then (s^n) mod d=1 mod d else returns d (0,1) n.
Proof.
  destruct (Nat.eqb_spec ((s*s) mod d) ((1+s) mod d)) as [root|miss].
  - now apply geometric_seed_return.
  - destruct prime as [hd divisors]. apply seed_return_coprime_determinant; [lia|].
    destruct (divisors _ (Nat.gcd_divide_l d (seed_det 1 s))) as [eq|eq]; [exact eq|].
    exfalso. apply miss,seed_root_determinant. rewrite <- eq at 1. apply Nat.gcd_divide_r.
Qed.

Theorem mod_eleven_seed_periods :
  exact_period 11 (1,4) 5 /\ exact_period 11 (1,8) 10 /\ exact_period 11 (0,1) 10.
Proof. split; [|split]; apply exact_period_certificate; split; [lia|split; reflexivity|lia|split; reflexivity|lia|split; reflexivity]. Qed.

Theorem seed_return_same_residues d x y n (eq : residue d x=residue d y) :
  returns d x n <-> returns d y n.
Proof. unfold returns; now rewrite eq. Qed.

Theorem seed_slope_unique d a b (hd : 1<d) (unit : Nat.gcd d a=1) :
  exists! s, s<d /\ (a*s) mod d=b mod d.
Proof.
  assert (ap : 0<a).
  { destruct a; [rewrite Nat.gcd_0_r in unit; lia|lia]. }
  destruct (Nat.gcd_bezout_pos a d ap) as [k [j id]].
  rewrite Nat.gcd_comm, unit in id.
  set (s:=(k*b) mod d).
  assert (lt : s<d) by (apply Nat.mod_upper_bound; lia).
  assert (slope : (a*s) mod d=b mod d).
  { unfold s. rewrite Nat.Div0.mul_mod_idemp_r. replace (a*(k*b)) with (b+(j*b)*d) by nia.
    apply Nat.Div0.mod_add. }
  exists s. split; [tauto|]. intros t [ht same].
  assert (scaled : (a*s) mod d=(a*t) mod d) by congruence.
  apply (seed_scaled_mod d a s t ltac:(lia)) in scaled.
  rewrite unit,Nat.div_1_r, !Nat.mod_small in scaled by lia. exact scaled.
Qed.

Theorem seed_slope_return d a b s n (hd : 0<d) (unit : Nat.gcd d a=1)
  (slope : (a*s) mod d=b mod d) : returns d (a,b) n <-> returns d (1,s) n.
Proof.
  assert (eq : residue d (a,b)=residue d (scale_pair a (1,s))).
  { unfold residue,scale_pair; cbn [fst snd]. rewrite Nat.mul_1_r,slope. reflexivity. }
  rewrite (seed_return_same_residues _ _ _ n eq),return_scaled_seed by exact hd.
  now rewrite unit,Nat.div_1_r.
Qed.

Theorem seed_return_zero_first d a b n (hd : 0<d) (zero : Nat.divide d a) :
  returns d (a,b) n <-> returns (d/Nat.gcd d b) (0,1) n.
Proof.
  assert (eq : residue d (a,b)=residue d (scale_pair b (0,1))).
  { unfold residue,scale_pair; cbn [fst snd]. apply Nat.Lcm0.mod_divide in zero.
    rewrite Nat.mul_0_r,Nat.mul_1_r,zero,Nat.Div0.mod_0_l. reflexivity. }
  rewrite (seed_return_same_residues _ _ _ n eq). apply return_scaled_seed; exact hd.
Qed.

Theorem prime_pair_return_test d a b n (prime : prime_factor d) :
  returns d (a,b) n <-> if Nat.eqb (a mod d) 0 then returns (d/Nat.gcd d b) (0,1) n else
    exists s, s<d /\ (a*s) mod d=b mod d /\
    (if Nat.eqb ((s*s) mod d) ((1+s) mod d) then (s^n) mod d=1 mod d else returns d (0,1) n).
Proof.
  pose proof (proj1 prime) as size.
  destruct (Nat.eqb_spec (a mod d) 0) as [zero|nonzero].
  - apply seed_return_zero_first; [lia|now apply Nat.Lcm0.mod_divide].
  - assert (unit : Nat.gcd d a=1).
    { destruct (proj2 prime _ (Nat.gcd_divide_l d a)) as [h|h]; [exact h|].
      exfalso. apply nonzero,Nat.Lcm0.mod_divide. rewrite <- h at 1. apply Nat.gcd_divide_r. }
    destruct (seed_slope_unique d a b size unit) as [s [[lt eq] _]].
    split; [intro ret; exists s; split; [exact lt|]; split; [exact eq|] |intros [t [_ [ht ret]]]].
    + apply (prime_seed_return_test d s n prime), (proj1 (seed_slope_return d a b s n ltac:(lia) unit eq)); exact ret.
    + apply (proj2 (seed_slope_return d a b t n ltac:(lia) unit ht)), (prime_seed_return_test d t n prime); exact ret.
Qed.

Definition scalar_order d s q := 0<q /\ (s^q) mod d=1 mod d /\
    forall k, 0<k -> (s^k) mod d=1 mod d -> q<=k.

Theorem seed_period_one_iff d a b : exact_period d (a,b) 1 <-> Nat.divide d a /\ Nat.divide d b.
Proof.
  assert (fixed : returns d (a,b) 1 <-> Nat.divide d a /\ Nat.divide d b).
  { unfold returns. rewrite <- residue_orbit. unfold residue,next; cbn [orbit next fst snd].
    pose proof (seed_cancel_mod d a 0 b b eq_refl) as cancel.
    rewrite Nat.add_0_l,Nat.Div0.mod_0_l in cancel.
    rewrite <- !Nat.Lcm0.mod_divide. split.
    - intro h. injection h as e f. apply cancel in f. intuition congruence.
    - intros [da db]. f_equal; [congruence|now apply cancel]. }
  split.
  - intros [_ hits]. apply fixed,hits,Nat.divide_refl.
  - intro div. apply fixed in div. split; [lia|]. intro n. split; [intro; apply Nat.divide_1_l|intro].
    replace n with (1*n) at 1 by lia. apply return_multiple; exact div.
Qed.

Local Lemma prime_unit_from_miss d a (pr : prime_factor d) (miss : ~Nat.divide d a) : Nat.gcd d a=1.
Proof.
  destruct (proj2 pr _ (Nat.gcd_divide_l d a)) as [eq|eq]; [exact eq|].
  exfalso. apply miss. rewrite <- eq at 1. apply Nat.gcd_divide_r.
Qed.

Local Lemma spectrum_transfer d x y q (eq : forall n, returns d x n <-> returns d y n)
    (h : exact_period d x q) : exact_period d y q.
Proof. split; [apply h|intro n; rewrite <- eq; apply h]. Qed.

Theorem prime_seed_period_alternatives d a b q (pr : prime_factor d)
    (nz : ~(Nat.divide d a /\ Nat.divide d b)) (h : exact_period d (a,b) q) :
    exact_period d (0,1) q \/ exists s, s<d /\ (s*s) mod d=(1+s) mod d /\ scalar_order d s q.
Proof.
  pose proof (proj1 pr) as hd.
  destruct (Nat.eq_dec (a mod d) 0) as [za|za].
  - apply Nat.Lcm0.mod_divide in za. assert (miss : ~Nat.divide d b) by tauto.
    left. eapply spectrum_transfer; [|exact h]. intro n.
    rewrite (seed_return_zero_first d a b n ltac:(lia) za), (prime_unit_from_miss _ _ pr miss),Nat.div_1_r.
    reflexivity.
  - assert (miss : ~Nat.divide d a) by (intro da; apply za,Nat.Lcm0.mod_divide; exact da).
    pose proof (prime_unit_from_miss _ _ pr miss) as unit.
    destruct (seed_slope_unique d a b hd unit) as [s [[lt eq] _]].
    assert (scaled : exact_period d (1,s) q).
    { eapply spectrum_transfer; [intro n; apply seed_slope_return; eauto; lia|exact h]. }
    destruct (Nat.eqb_spec ((s*s) mod d) ((1+s) mod d)) as [root|no].
    + right. exists s. split; [exact lt|]. split; [exact root|]. apply (geometric_seed_period d s root q); exact scaled.
    + left. eapply spectrum_transfer; [|exact scaled]. intro n. rewrite (prime_seed_return_test _ _ _ pr).
      destruct (Nat.eqb_spec ((s*s) mod d) ((1+s) mod d)); [contradiction|reflexivity].
Qed.

Theorem prime_nonzero_period_spectrum d q (pr : prime_factor d) :
  (exists a b, ~(Nat.divide d a /\ Nat.divide d b) /\ exact_period d (a,b) q) <->
  exact_period d (0,1) q \/ exists s, s<d /\ (s*s) mod d=(1+s) mod d /\ scalar_order d s q.
Proof.
  assert (unit : ~Nat.divide d 1) by (intro div; apply Nat.divide_1_r in div; pose proof (proj1 pr); lia).
  split.
  - intros [a [b [nz h]]]. exact (prime_seed_period_alternatives _ _ _ _ pr nz h).
  - intros [fib|[s [lt [root ord]]]].
    + exists 0,1; tauto.
    + exists 1,s. split; [tauto|]. apply (geometric_seed_period d s root q); exact ord.
Qed.

Theorem prime_period_spectrum d q (pr : prime_factor d) :
  (exists a b, exact_period d (a,b) q) <->
  q=1 \/ exact_period d (0,1) q \/ exists s, s<d /\ (s*s) mod d=(1+s) mod d /\ scalar_order d s q.
Proof.
  split.
  - intros [a [b h]].
    destruct (Nat.eq_dec (a mod d) 0), (Nat.eq_dec (b mod d) 0).
    + left. eapply exact_period_unique; [exact h|apply seed_period_one_iff].
      split; now apply Nat.Lcm0.mod_divide.
    + right. eapply prime_seed_period_alternatives; [exact pr| |exact h].
      intros [_ div]; apply Nat.Lcm0.mod_divide in div; contradiction.
    + right. eapply prime_seed_period_alternatives; [exact pr| |exact h].
      intros [div _]; apply Nat.Lcm0.mod_divide in div; contradiction.
    + right. eapply prime_seed_period_alternatives; [exact pr| |exact h].
      intros [div _]; apply Nat.Lcm0.mod_divide in div; contradiction.
  - intros [->|other].
    + exists 0,0. apply seed_period_one_iff. split; apply Nat.divide_0_r.
    + apply (prime_nonzero_period_spectrum d q pr) in other. destruct other as [a [b [_ h]]]. now exists a,b.
Qed.

Theorem rootless_prime_period d a b q (pr : prime_factor d) (nz : ~(Nat.divide d a /\ Nat.divide d b))
    (none : forall s, s<d -> (s*s) mod d<>(1+s) mod d) (fib : exact_period d (0,1) q) :
    exact_period d (a,b) q.
Proof.
  pose proof (proj1 pr) as hd. destruct (bounded_exact_period d ltac:(lia) (a,b)) as [t [pos [_ hits]]].
  assert (h : exact_period d (a,b) t) by (split; assumption).
  destruct (prime_seed_period_alternatives _ _ _ _ pr nz h) as [f|[s [lt [root _]]]].
  - now rewrite <- (exact_period_unique _ _ _ _ f fib).
  - exfalso; exact (none s lt root).
Qed.

Theorem mod_eleven_period_spectrum q :
  (exists a b, exact_period 11 (a,b) q) <-> q=1 \/ q=5 \/ q=10.
Proof.
  assert (pr : prime_factor 11).
  { split; [lia|]. intros k div. pose proof (Nat.divide_pos_le k 11 ltac:(lia) div) as le.
    apply Nat.Lcm0.mod_divide in div. do 12 (destruct k as [|k]; [cbn in *; lia|]). lia. }
  destruct mod_eleven_seed_periods as [four [eight fib]]. split.
  - intros h. apply (prime_period_spectrum _ _ pr) in h. destruct h as [one|[f|[s [lt [root ord]]]]].
    + tauto.
    + right; right. exact (exact_period_unique _ _ _ _ f fib).
    + assert (cases : s=4 \/ s=8).
      { do 11 (destruct s as [|s]; [cbn in *; lia|]). lia. }
      apply (geometric_seed_period 11 s root q) in ord. destruct cases as [e|e]; subst s.
      * right; left. exact (exact_period_unique _ _ _ _ ord four).
      * right; right. exact (exact_period_unique _ _ _ _ ord eight).
  - intros [e|[e|e]]; subst q.
    + exists 0,0. apply seed_period_one_iff. split; apply Nat.divide_0_r.
    + now exists 1,4.
    + now exists 0,1.
Qed.

Definition pair_det (x y : pair) :=
  (fst x*snd y - snd x*fst y) + (snd x*fst y - fst x*snd y).

Theorem pair_determinant_advance x y : pair_det (next x) (next y)=pair_det x y.
Proof.
  destruct x as [a b], y as [c e]. unfold pair_det,next; cbn [fst snd].
  assert (b*(c+e)+a*e=(a+b)*e+b*c) by ring. lia.
Qed.

Theorem pair_determinant_orbit x y n :
  pair_det (orbit next x n) (orbit next y n)=pair_det x y.
Proof. induction n; [reflexivity|]. cbn [orbit]. now rewrite pair_determinant_advance. Qed.

Local Lemma basis_scale d s x n (h : returns d x n) : returns d (scale_pair s x) n.
Proof.
  pose proof (return_seed_action d (s,0) x n h) as ret.
  unfold scale_pair,seed_action in *; cbn [fst snd] in *. now rewrite !Nat.mul_0_l,!Nat.add_0_r,Nat.add_0_l in ret.
Qed.

Local Lemma basis_vertical_gap d n z u v (le : u<=v) (lo : returns d (z,u) n)
    (hi : returns d (z,v) n) : returns d (0,v-u) n.
Proof.
  apply (proj1 (return_seed_sum_cancel d (0,v-u) (z,u) n lo)).
  unfold seed_sum; cbn [fst snd]. replace (v-u+u) with v by lia. exact hi.
Qed.

Theorem pair_return_reduced d x y n (hd : 0<d) (hx : returns d x n) (hy : returns d y n) :
  returns (d/Nat.gcd d (pair_det x y)) (0,1) n.
Proof.
  destruct x as [a b], y as [c e].
  pose proof (basis_scale _ c _ _ hx) as l. pose proof (basis_scale _ a _ _ hy) as r.
  unfold scale_pair in l,r; cbn [fst snd] in l,r.
  rewrite (Nat.mul_comm c a),(Nat.mul_comm c b) in l.
  apply (proj1 (return_scaled_seed _ _ (0,1) n hd)).
  unfold scale_pair,pair_det; cbn [fst snd]; rewrite Nat.mul_0_r,Nat.mul_1_r.
  destruct (le_dec (b*c) (a*e)) as [le|gt].
  - replace (b*c-a*e) with 0 by lia. rewrite Nat.add_0_r. exact (basis_vertical_gap _ _ _ _ _ le l r).
  - assert (le : a*e<=b*c) by lia. replace (a*e-b*c) with 0 by lia.
    exact (basis_vertical_gap _ _ _ _ _ le r l).
Qed.

Theorem basis_return_test d x y n (hd : 0<d) (unit : Nat.gcd d (pair_det x y)=1) :
  returns d (0,1) n <-> returns d x n /\ returns d y n.
Proof.
  split; [intro h; split; now apply (proj1 (fib_return_universal d n))|].
  intros [hx hy]. pose proof (pair_return_reduced d x y n hd hx hy) as h. now rewrite unit,Nat.div_1_r in h.
Qed.

Theorem basis_period_lcm d x y p q (hd : 0<d) (unit : Nat.gcd d (pair_det x y)=1)
    (px : exact_period d x p) (qy : exact_period d y q) : exact_period d (0,1) (Nat.lcm p q).
Proof.
  destruct px as [pos px], qy as [pos' qy]. split.
  - destruct (Nat.eq_dec (Nat.lcm p q) 0) as [eq|ne]; [apply Nat.lcm_eq_0 in eq; lia|lia].
  - intro n. rewrite (basis_return_test d x y n hd unit),px,qy. split.
    + intros [u v]; now apply Nat.lcm_least.
    + intro h; split; eapply Nat.divide_trans; [apply Nat.divide_lcm_l|exact h|apply Nat.divide_lcm_r|exact h].
Qed.

Local Lemma root_pair_det s t (le : s<=t) : pair_det (1,s) (1,t)=t-s.
Proof. unfold pair_det; cbn [fst snd]. rewrite Nat.mul_1_l,Nat.mul_1_r. lia. Qed.

Theorem split_root_return d s t n (hd : 0<d) (le : s<=t) (unit : Nat.gcd d (t-s)=1)
    (rs : (s*s) mod d=(1+s) mod d) (rt : (t*t) mod d=(1+t) mod d) :
  returns d (0,1) n <-> (s^n) mod d=1 mod d /\ (t^n) mod d=1 mod d.
Proof.
  rewrite <- (geometric_seed_return _ _ rs), <- (geometric_seed_return _ _ rt).
  apply basis_return_test; [exact hd|now rewrite root_pair_det].
Qed.

Theorem split_root_period_lcm d s t p q (hd : 0<d) (le : s<=t) (unit : Nat.gcd d (t-s)=1)
    (rs : (s*s) mod d=(1+s) mod d) (rt : (t*t) mod d=(1+t) mod d)
    (os : scalar_order d s p) (ot : scalar_order d t q) : exact_period d (0,1) (Nat.lcm p q).
Proof.
  apply (basis_period_lcm d (1,s) (1,t)); [exact hd|now rewrite root_pair_det|
    now apply (geometric_seed_period d s rs p)|now apply (geometric_seed_period d t rt q)].
Qed.

Theorem prime_split_period_lcm d s t p q (pr : prime_factor d) (lt : s<t) (upper : t<d)
    (rs : (s*s) mod d=(1+s) mod d) (rt : (t*t) mod d=(1+t) mod d)
    (os : scalar_order d s p) (ot : scalar_order d t q) : exact_period d (0,1) (Nat.lcm p q).
Proof.
  apply (split_root_period_lcm d s t p q); try assumption; try lia.
  apply prime_unit_from_miss; [exact pr|]. intro div. apply Nat.divide_pos_le in div; lia.
Qed.

Theorem nonunit_root_gap_example :
  (43*43) mod 95=(1+43) mod 95 /\ (53*53) mod 95=(1+53) mod 95 /\ Nat.gcd 95 (53-43)=5 /\
  returns 95 (1,43) 36 /\ returns 95 (1,53) 36 /\ ~returns 95 (0,1) 36.
Proof. vm_compute; repeat split; discriminate. Qed.

Theorem split_root_sum d s t (le : s<=t) (unit : Nat.gcd d (t-s)=1)
    (rs : (s*s) mod d=(1+s) mod d) (rt : (t*t) mod d=(1+t) mod d) :
    (s+t) mod d=1 mod d.
Proof.
  destruct d as [|d].
  - rewrite !Nat.mod_0_r in *. destruct s as [|[|s]]; cbn in rs; nia.
  - assert (diff : (t-s)*(s+t)+s*s=t*t).
    { set (k:=t-s). assert (eq : t=s+k) by (unfold k; lia). rewrite eq; ring. }
    pose proof (seed_cancel_mod (S d) ((t-s)*(s+t)) ((t-s)*1) (s*s) (1+s) rs) as cancel.
    assert (h : ((t-s)*(s+t)) mod (S d)=((t-s)*1) mod (S d)).
    { apply cancel. rewrite diff. replace ((t-s)*1+(1+s)) with (1+t) by lia. exact rt. }
    apply (seed_scaled_mod (S d) (t-s) (s+t) 1 ltac:(lia)) in h.
    now rewrite unit,Nat.div_1_r in h.
Qed.

Theorem conjugate_root_product d s t (rs : (s*s) mod d=(1+s) mod d) (sum : (s+t) mod d=1 mod d) :
    (s*t+1) mod d=0 mod d.
Proof.
  apply (proj1 (seed_cancel_mod d (s*t+1) 0 s s eq_refl)).
  pose proof (seed_mul_congr d _ _ s sum) as m.
  replace (s*t+1+s) with (s*t+(1+s)) by lia.
  rewrite (Nat.Div0.add_mod (s*t) (1+s)), <- rs, <- Nat.Div0.add_mod.
  replace (s*t+s*s) with (s*(s+t)) by ring.
  now rewrite Nat.mul_1_r in m.
Qed.

Local Lemma one_power_congr d a b k (h : a mod d=b mod d) : (a^k) mod d=(b^k) mod d.
Proof. induction k; [reflexivity|]. cbn [Nat.pow]. rewrite (Nat.Div0.mul_mod a),(Nat.Div0.mul_mod b),h,IHk. reflexivity. Qed.

Theorem negative_unit_powers d u k (neg : (u+1) mod d=0 mod d) :
    (u^(2*k)) mod d=1 mod d /\ (u^(S (2*k))) mod d=u mod d.
Proof.
  assert (sq : (u^2) mod d=1 mod d).
  { apply (proj1 (seed_cancel_mod d (u^2) 1 u u eq_refl)).
    replace (u^2+u) with (u*(u+1)) by (cbn [Nat.pow]; ring).
    rewrite (seed_mul_congr _ _ _ u neg), Nat.mul_0_r,Nat.add_comm. symmetry; exact neg. }
  pose proof (one_power_congr _ _ _ k sq) as even.
  rewrite <- Nat.pow_mul_r,Nat.pow_1_l in even. split; [exact even|].
  cbn [Nat.pow]. pose proof (seed_mul_congr _ _ _ u even) as odd. now rewrite Nat.mul_1_r in odd.
Qed.

Theorem negative_unit_power_test d u n (hd : 2<d) (neg : (u+1) mod d=0 mod d) :
    (u^n) mod d=1 mod d <-> Nat.divide 2 n.
Proof.
  split.
  - intro h. destruct (Nat.eq_dec (n mod 2) 0) as [even|odd]; [now apply Nat.Lcm0.mod_divide|].
    pose proof (Nat.div_mod n 2 ltac:(lia)). pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
    assert (idx : n=S (2*(n/2))) by lia. rewrite idx in h at 1.
    rewrite (proj2 (negative_unit_powers d u (n/2) neg)) in h.
    rewrite (Nat.Div0.add_mod u 1), h, <- Nat.Div0.add_mod in neg.
    change (2 mod d=0 mod d) in neg. rewrite !Nat.mod_small in neg by lia. discriminate.
  - intros [k ->]. rewrite Nat.mul_comm. apply (negative_unit_powers d u k neg).
Qed.

Theorem split_one_root_return d s t n (hd : 2<d) (unit : Nat.gcd d (pair_det (1,s) (1,t))=1)
    (rs : (s*s) mod d=(1+s) mod d) (rt : (t*t) mod d=(1+t) mod d) :
    returns d (0,1) n <-> Nat.divide 2 n /\ (s^n) mod d=1 mod d.
Proof.
  assert (sum : (s+t) mod d=1 mod d).
  { destruct (le_dec s t) as [le|gt].
    - apply (split_root_sum d s t le); [now rewrite root_pair_det in unit|exact rs|exact rt].
    - assert (le : t<=s) by lia. rewrite Nat.add_comm. apply (split_root_sum d t s le); [|exact rt|exact rs].
      unfold pair_det in unit; cbn [fst snd] in unit. rewrite Nat.mul_1_l,Nat.mul_1_r in unit.
      replace (t-s) with 0 in unit by lia. exact unit. }
  pose proof (negative_unit_power_test d (s*t) n hd (conjugate_root_product d s t rs sum)) as par.
  rewrite Nat.pow_mul_l in par. rewrite (basis_return_test d (1,s) (1,t) n ltac:(lia) unit),
    (geometric_seed_return d s rs),(geometric_seed_return d t rt).
  assert (collapse : (s^n) mod d=1 mod d -> (s^n*t^n) mod d=(t^n) mod d).
  { intro hs. pose proof (seed_mul_congr d _ _ (t^n) hs) as h.
    now rewrite Nat.mul_comm, Nat.mul_1_r in h. }
  split; [intros [hs ht]; split; [apply par; now rewrite collapse|exact hs]|
    intros [even hs]; split; [exact hs|apply par in even; now rewrite collapse in even]].
Qed.

Theorem split_one_root_period d s t q (hd : 2<d) (unit : Nat.gcd d (pair_det (1,s) (1,t))=1)
    (rs : (s*s) mod d=(1+s) mod d) (rt : (t*t) mod d=(1+t) mod d) (ord : scalar_order d s q) :
    exact_period d (0,1) (Nat.lcm 2 q).
Proof.
  apply (geometric_seed_period d s rs q) in ord. destruct ord as [pos hits]. split.
  - destruct (Nat.eq_dec (Nat.lcm 2 q) 0) as [eq|ne]; [apply Nat.lcm_eq_0 in eq; lia|lia].
  - intro n. rewrite (split_one_root_return d s t n hd unit rs rt), <- (geometric_seed_return d s rs n),hits.
    split; [intros [a b]; now apply Nat.lcm_least|].
    intro h; split; eapply Nat.divide_trans; [apply Nat.divide_lcm_l|exact h|apply Nat.divide_lcm_r|exact h].
Qed.

Definition companion_root d s := (1+(d-1)*s) mod d.

Theorem companion_root_sum d s (hd : 0<d) : (s+companion_root d s) mod d=1 mod d.
Proof.
  unfold companion_root. rewrite Nat.Div0.add_mod_idemp_r.
  replace (s+(1+(d-1)*s)) with (1+s*d).
  - apply Nat.Div0.mod_add.
  - destruct d as [|d]; [lia|]. replace (S d-1) with d by lia. ring.
Qed.

Theorem companion_root_equation d s (hd : 0<d) (rs : (s*s) mod d=(1+s) mod d) :
    (companion_root d s * companion_root d s) mod d=(1+companion_root d s) mod d.
Proof.
  set (t:=companion_root d s). assert (sum : (s+t) mod d=1 mod d) by now apply companion_root_sum.
  pose proof (conjugate_root_product d s t rs sum) as neg.
  pose proof (seed_mul_congr d _ _ t sum) as m. rewrite Nat.mul_1_r in m.
  replace (1+t) with (t+1) by ring.
  rewrite (Nat.Div0.add_mod t 1), <- m, <- Nat.Div0.add_mod.
  replace (t*(s+t)+1) with (t*t+(s*t+1)) by ring.
  rewrite (Nat.Div0.add_mod (t*t) (s*t+1)),neg, <- Nat.Div0.add_mod, Nat.add_0_r. reflexivity.
Qed.

Local Lemma disc_gap_square s t : (pair_det (1,s) (1,t))^2+4*s*t=(s+t)^2.
Proof.
  unfold pair_det; cbn [fst snd]; rewrite !Nat.mul_1_l,!Nat.mul_1_r.
  destruct (le_dec s t) as [le|gt].
  - replace (s-t) with 0 by lia. rewrite Nat.add_0_r. set (k:=t-s).
    assert (e : t=s+k) by (unfold k; lia). rewrite e. cbn [Nat.pow]; ring.
  - replace (t-s) with 0 by lia. rewrite Nat.add_0_l. set (k:=s-t).
    assert (e : s=t+k) by (unfold k; lia). rewrite e. cbn [Nat.pow]; ring.
Qed.

Theorem root_gap_discriminant d s t (rs : (s*s) mod d=(1+s) mod d) (sum : (s+t) mod d=1 mod d) :
  ((pair_det (1,s) (1,t))^2) mod d=5 mod d.
Proof.
  set (g:=pair_det (1,s) (1,t)).
  pose proof (seed_mul_congr _ _ _ 4 (conjugate_root_product _ _ _ rs sum)) as neg.
  pose proof (one_power_congr _ _ _ 2 sum) as sq.
  change (5 mod d) with ((1^2+4) mod d).
  rewrite (Nat.Div0.add_mod (1^2) 4), <- sq, <- Nat.Div0.add_mod, <- disc_gap_square.
  fold g. replace (g^2+4*s*t+4) with (g^2+4*(s*t+1)) by ring.
  rewrite (Nat.Div0.add_mod (g^2) (4*(s*t+1))), neg, <- Nat.Div0.add_mod,Nat.mul_0_r,Nat.add_0_r. reflexivity.
Qed.

Local Lemma disc_square_unit d k : Nat.gcd d (k^2)=1 <-> Nat.gcd d k=1.
Proof.
  replace (k^2) with (k*k) by (cbn [Nat.pow]; ring). split; intro unit; apply Nat.divide_1_r.
  - rewrite <- unit. apply Nat.gcd_greatest; [apply Nat.gcd_divide_l|].
    eapply Nat.divide_trans; [apply Nat.gcd_divide_r|apply Nat.divide_factor_r].
  - set (q:=Nat.gcd d (k*k)).
    assert (qd : Nat.divide q d) by apply Nat.gcd_divide_l.
    assert (qk : Nat.gcd q k=1).
    { apply Nat.divide_1_r. rewrite <- unit. apply Nat.gcd_greatest; [|apply Nat.gcd_divide_r].
      eapply Nat.divide_trans; [apply Nat.gcd_divide_l|exact qd]. }
    rewrite <- unit. apply Nat.gcd_greatest; [exact qd|].
    apply (Nat.gauss q k k); [apply Nat.gcd_divide_r|exact qk].
Qed.

Theorem root_gap_unit_iff d s t (rs : (s*s) mod d=(1+s) mod d) (sum : (s+t) mod d=1 mod d) :
  Nat.gcd d (pair_det (1,s) (1,t))=1 <-> Nat.gcd d 5=1.
Proof.
  rewrite <- disc_square_unit, <- (Nat.Lcm0.gcd_mod ((pair_det (1,s) (1,t))^2) d),
    (root_gap_discriminant d s t rs sum), Nat.Lcm0.gcd_mod. reflexivity.
Qed.

Theorem single_root_return d s n (hd : 2<d) (five : Nat.gcd d 5=1) (rs : (s*s) mod d=(1+s) mod d) :
    returns d (0,1) n <-> Nat.divide 2 n /\ (s^n) mod d=1 mod d.
Proof.
  apply (split_one_root_return d s (companion_root d s) n); [exact hd| |exact rs|now apply companion_root_equation; try lia].
  apply (root_gap_unit_iff d s _ rs (companion_root_sum d s ltac:(lia))); exact five.
Qed.

Theorem single_root_period d s q (hd : 2<d) (five : Nat.gcd d 5=1)
    (rs : (s*s) mod d=(1+s) mod d) (ord : scalar_order d s q) : exact_period d (0,1) (Nat.lcm 2 q).
Proof.
  apply (split_one_root_period d s (companion_root d s) q); [exact hd| |exact rs|apply companion_root_equation; [lia|exact rs]|exact ord].
  apply (root_gap_unit_iff d s _ rs (companion_root_sum d s ltac:(lia))); exact five.
Qed.

Theorem ramified_five_example :
  (3*3) mod 5=(1+3) mod 5 /\ scalar_order 5 3 4 /\ exact_period 5 (0,1) 20.
Proof. split; [reflexivity|]. split; [|exact pisano_five].
  apply (proj1 (geometric_seed_period 5 3 eq_refl 4)), exact_period_certificate.
  split; [lia|]. split; reflexivity.
Qed.

Definition cycle_states d x p := map (orbit (step d) (residue d x)) (seq 0 p).

Theorem exact_period_same_residues d x y p (eq : residue d x=residue d y) :
  exact_period d x p <-> exact_period d y p.
Proof. unfold exact_period, returns. now rewrite eq. Qed.

Theorem exact_period_orbit d x k p : exact_period d (orbit next x k) p <-> exact_period d x p.
Proof. induction k as [|k ih]; [reflexivity|]. cbn [orbit]. now rewrite exact_period_advance. Qed.

Theorem exact_period_cycle_member d x y m p (mem : In (residue d y) (cycle_states d x m)) :
  exact_period d y p <-> exact_period d x p.
Proof.
  apply in_map_iff in mem. destruct mem as [k [eq _]]. rewrite <- residue_orbit in eq.
  rewrite (exact_period_same_residues _ _ _ p (eq_sym eq)). apply exact_period_orbit.
Qed.

Theorem cycle_phase_collision d x p (period : exact_period d x p) j n :
  orbit (step d) (residue d x) (j+n)=orbit (step d) (residue d x) j <-> Nat.divide p n.
Proof.
  pose proof (proj2 (proj2 (exact_period_orbit d x j p) period) n) as hit.
  unfold returns in hit. rewrite <- residue_orbit, <- orbit_add in hit.
  now rewrite <- !residue_orbit.
Qed.

Theorem cycle_phase_distinct d x p i j (period : exact_period d x p) (lt : i<j) (bound : j<p) :
  orbit (step d) (residue d x) i <> orbit (step d) (residue d x) j.
Proof.
  intro eq. assert (hit : Nat.divide p (j-i)).
  { apply (cycle_phase_collision d x p period i (j-i)). replace (i+(j-i)) with j by lia. symmetry; exact eq. }
  pose proof (Nat.divide_pos_le p (j-i) ltac:(lia) hit). lia.
Qed.

Theorem cycle_phase_unique d x y p (period : exact_period d x p) (mem : In y (cycle_states d x p)) :
  exists! k, k<p /\ orbit (step d) (residue d x) k=y.
Proof.
  apply in_map_iff in mem. destruct mem as [k [eq hk]]. apply in_seq in hk.
  exists k. split; [split; [lia|exact eq]|]. intros j [bound same].
  destruct (Nat.lt_trichotomy k j) as [lt|[equal|gt]]; [|exact equal|].
  - exfalso. apply (cycle_phase_distinct d x p k j period lt bound); congruence.
  - exfalso. apply (cycle_phase_distinct d x p j k period gt ltac:(lia)); congruence.
Qed.

Definition five_class a b :=
  if andb (a =? 0) (b =? 0) then 1 else if b =? ((3*a) mod 5) then 4 else 20.
Definition five_representative p : pair :=
  if p =? 1 then (0,0) else if p =? 4 then (1,3) else (0,1).

Theorem mod_five_cycle_cover a b :
  let p := five_class (a mod 5) (b mod 5) in
  In (residue 5 (a,b)) (cycle_states 5 (five_representative p) p).
Proof.
  cbv zeta. unfold residue at 1; cbn [fst snd].
  pose proof (Nat.mod_upper_bound a 5 ltac:(lia)) as ha.
  pose proof (Nat.mod_upper_bound b 5 ltac:(lia)) as hb.
  remember (a mod 5) as i in *. remember (b mod 5) as j in *.
  clear Heqi Heqj a b. destruct i as [|[|[|[|[|i]]]]]; try lia;
    destruct j as [|[|[|[|[|j]]]]]; try lia; vm_compute; intuition congruence.
Qed.

Theorem mod_five_seed_period a b : exact_period 5 (a,b) (five_class (a mod 5) (b mod 5)).
Proof.
  apply (proj2 (exact_period_cycle_member _ _ _ _ _ (mod_five_cycle_cover a b))).
  unfold five_class. destruct (andb (a mod 5 =? 0) (b mod 5 =? 0));
    [|destruct (b mod 5 =? (3*(a mod 5)) mod 5)].
  all: apply exact_period_certificate; split; [lia|split; reflexivity].
Qed.

Theorem mod_five_unique_phase a b :
  let p := five_class (a mod 5) (b mod 5) in
  exists! k, k<p /\ orbit (step 5) (five_representative p) k=residue 5 (a,b).
Proof.
  set (p:=five_class (a mod 5) (b mod 5)).
  pose proof (mod_five_cycle_cover a b) as mem. fold p in mem.
  pose proof (proj1 (exact_period_cycle_member _ _ _ _ _ mem) (mod_five_seed_period a b)) as per.
  change (exact_period 5 (five_representative p) p) in per.
  pose proof (cycle_phase_unique _ _ _ _ per mem) as unique.
  assert (red : residue 5 (five_representative p)=five_representative p).
  { unfold five_representative. destruct (p =? 1); [|destruct (p =? 4)]; reflexivity. }
  now rewrite red in unique.
Qed.

Theorem mod_five_seed_return a b n :
  returns 5 (a,b) n <-> Nat.divide (five_class (a mod 5) (b mod 5)) n.
Proof. exact (proj2 (mod_five_seed_period a b) n). Qed.

Theorem mod_five_period_spectrum q :
  (exists a b, exact_period 5 (a,b) q) <-> q=1 \/ q=4 \/ q=20.
Proof.
  split.
  - intros [a [b h]]. rewrite (exact_period_unique _ _ _ _ h (mod_five_seed_period a b)).
    unfold five_class. destruct (andb (a mod 5 =? 0) (b mod 5 =? 0));
      [|destruct (b mod 5 =? (3*(a mod 5)) mod 5)]; auto.
  - intros [h|[h|h]]; subst q.
    + exists 0,0. exact (mod_five_seed_period 0 0).
    + exists 1,3. exact (mod_five_seed_period 1 3).
    + exists 0,1. exact pisano_five.
Qed.

Definition five_class_count p :=
  count_occ Nat.eq_dec (flat_map (fun a => map (five_class a) (seq 0 5)) (seq 0 5)) p.

Theorem mod_five_cycle_counts : five_class_count 1=1 /\ five_class_count 4=4 /\ five_class_count 20=20.
Proof. repeat split; reflexivity. Qed.

Theorem block_return_test d t p a b (hd : 0<d)
  (block : orbit next (1,0) p=(1+d*a,d*b)) :
  returns (d*t) (0,1) p <-> Nat.divide t a /\ Nat.divide t b.
Proof.
  change (returns (d*t) (next (1,0)) p <-> Nat.divide t a /\ Nat.divide t b). rewrite return_advance_iff.
  unfold returns. rewrite <- residue_orbit,block. unfold residue; cbn [fst snd].
  assert (first : (1+d*a) mod (d*t)=1 mod (d*t) <-> Nat.divide t a).
  { rewrite <- (Nat.mul_divide_cancel_l t a d ltac:(lia)).
    replace (d*a) with ((1+d*a)-1) at 2 by lia.
    rewrite <- (mod_eq_gap (d*t) 1 (1+d*a) ltac:(lia)); intuition congruence. }
  rewrite Nat.Div0.mod_0_l. rewrite <- (Nat.mul_divide_cancel_l t b d ltac:(lia)), <- (Nat.Lcm0.mod_divide (d*b) (d*t)).
  split.
  - intro eq. injection eq as x y. split; [apply first; exact x|exact y].
  - intros [x y]. f_equal; [apply first; exact x|exact y].
Qed.

Theorem lift_return_equivalence d t n (hd : 1<d) (ht : 0<t)
  (square : Nat.divide (t*t) d) (hit : returns d (0,1) n) :
  returns (d*t*t) (0,1) (n*t) <-> returns (d*t) (0,1) n.
Proof.
  destruct (block_coefficients d n hd hit) as (a & b & block).
  destruct (block_expansion d n a b block t) as (r & s & eq).
  destruct square as [h dh].
  assert (next_block : orbit next (1,0) (n*t)=(1+(d*t)*(a+t*(h*r)),(d*t)*(b+t*(h*s)))).
  { rewrite eq,dh. f_equal; ring. }
  rewrite (block_return_test (d*t) t (n*t) _ _ ltac:(nia) next_block),(block_return_test d t n a b ltac:(lia) block).
  assert (keep : forall u v, Nat.divide t (u+t*v) <-> Nat.divide t u).
  { intros u v. rewrite <- !Nat.Lcm0.mod_divide, (Nat.mul_comm t v), Nat.Div0.mod_add. reflexivity. }
  now rewrite !keep.
Qed.

Theorem full_lift_step d t p (hd : 1<d) (ht : 0<t) (square : Nat.divide (t*t) d)
  (old : exact_period d (0,1) p) (lifted : exact_period (d*t) (0,1) (p*t)) :
  exact_period (d*t*t) (0,1) (p*t*t).
Proof.
  assert (hit : returns (d*t*t) (0,1) (p*t*t)).
  { apply return_lift; [nia|apply Nat.divide_factor_r|apply lifted, Nat.divide_refl]. }
  split; [destruct lifted; nia|]. intro n. split.
  - intro hn. pose proof (return_project (d*t) (d*t*t) (0,1) n (Nat.divide_factor_l _ _) hn) as lower.
    apply lifted in lower. destruct lower as [k hk].
    replace n with ((p*k)*t) in * by (rewrite hk; ring).
    assert (base : returns d (0,1) (p*k)) by (apply old, Nat.divide_factor_l).
    apply (lift_return_equivalence d t (p*k) hd ht square base) in hn.
    apply Nat.mul_divide_mono_r, lifted, hn.
  - intros [k ->]. rewrite (Nat.mul_comm k (p*t*t)). now apply return_multiple.
Qed.

Theorem full_lift_tower d t p (hd : 1<d) (ht : 0<t) (square : Nat.divide (t*t) d)
  (old : exact_period d (0,1) p) (lifted : exact_period (d*t) (0,1) (p*t)) j :
  exact_period (d*t^j) (0,1) (p*t^j).
Proof.
  assert (chain : forall k, exact_period (d*t^k) (0,1) (p*t^k) /\
    exact_period (d*t^k*t) (0,1) (p*t^k*t)).
  { induction k as [|k [lo hi]].
    - now rewrite Nat.pow_0_r,!Nat.mul_1_r.
    - rewrite Nat.pow_succ_r', (Nat.mul_comm t (t^k)), !Nat.mul_assoc.
      split; [exact hi|]. apply full_lift_step; try assumption.
      + pose proof (Nat.pow_nonzero t k ltac:(lia)); nia.
      + now apply Nat.divide_mul_l. }
  exact (proj1 (chain j)).
Qed.

Theorem pisano_nine : exact_period 9 (0,1) 24.
Proof. apply exact_period_certificate. split; [lia|]. split; reflexivity. Qed.
Theorem pisano_twenty_seven : exact_period 27 (0,1) 72.
Proof. apply exact_period_certificate. split; [lia|]. split; vm_compute; reflexivity. Qed.

Theorem pisano_two_powers j : exact_period (2^(j+1)) (0,1) (3*2^j).
Proof.
  destruct j as [|j]; [exact pisano_two|].
  replace (S j+1) with (S (S j)) by lia. rewrite !Nat.pow_succ_r'.
  replace (2*(2*2^j)) with (4*2^j) by ring.
  replace (3*(2*2^j)) with (6*2^j) by ring.
  apply full_lift_tower; [lia|lia|apply Nat.divide_refl|exact pisano_four|exact pisano_eight].
Qed.

Theorem pisano_three_powers j : exact_period (3^(j+1)) (0,1) (8*3^j).
Proof.
  destruct j as [|j]; [exact pisano_three|].
  replace (S j+1) with (S (S j)) by lia. rewrite !Nat.pow_succ_r'.
  replace (3*(3*3^j)) with (9*3^j) by ring.
  replace (8*(3*3^j)) with (24*3^j) by ring.
  apply full_lift_tower; [lia|lia|apply Nat.divide_refl|exact pisano_nine|exact pisano_twenty_seven].
Qed.

Theorem pisano_five_powers j : exact_period (5^(j+1)) (0,1) (20*5^j).
Proof.
  destruct j as [|j]; [exact pisano_five|].
  replace (S j+1) with (S (S j)) by lia. rewrite !Nat.pow_succ_r'.
  replace (5*(5*5^j)) with (25*5^j) by ring.
  replace (20*(5*5^j)) with (100*5^j) by ring.
  apply full_lift_tower; [lia|lia|apply Nat.divide_refl|exact pisano_twenty_five|exact pisano_one_twenty_five].
Qed.

Theorem pisano_ten_thousand : exact_period (10^4) (0,1) (15*1000).
Proof. exact (exact_period_lcm _ _ _ _ _ (pisano_two_powers 3) (pisano_five_powers 3)). Qed.

Theorem decimal_power_exact j : exact_period (10^(j+3)) (0,1) (1500*10^j).
Proof.
  rewrite Nat.pow_add_r, Nat.mul_comm. change (exact_period (1000*10^j) (0,1) (1500*10^j)).
  apply full_lift_tower; [lia|lia|exists 10; reflexivity|exact pisano_thousand|exact pisano_ten_thousand].
Qed.

Theorem fib_sequence_shift_iff d s :
  (forall n, fib (s+n) mod d=fib n mod d) <-> returns d (0,1) s.
Proof.
  split.
  - intro shift. unfold returns. rewrite <- residue_orbit,fib_pair.
    unfold residue; cbn [fst snd]. f_equal.
    + specialize (shift 0). now rewrite Nat.add_0_r in shift.
    + specialize (shift 1). now rewrite Nat.add_1_r in shift.
  - intros ret n. pose proof (return_shift (step d) (residue d (0,1)) s n ret) as eq.
    rewrite <- !residue_orbit, !fib_pair in eq. exact (f_equal fst eq).
Qed.

Definition decimal_period w :=
  match w with 0 => 1 | 1 => 60 | 2 => 300 | S (S (S j)) => 1500*10^j end.

Theorem decimal_width_exact w : exact_period (10^w) (0,1) (decimal_period w).
Proof.
  destruct w as [|[|[|j]]].
  - apply exact_period_certificate. split; [cbv; lia|]. split; reflexivity.
  - exact pisano_ten.
  - exact pisano_hundred.
  - replace (S (S (S j))) with (j+3) at 1 by lia. exact (decimal_power_exact j).
Qed.

Theorem decimal_digit_shift w s :
  (forall n, fib (s+n) mod (10^w)=fib n mod (10^w)) <-> Nat.divide (decimal_period w) s.
Proof. rewrite fib_sequence_shift_iff. exact (proj2 (decimal_width_exact w) s). Qed.

Theorem seed_block_return_test d t n a b (hd : 0<d)
  (block : orbit next (1,0) n=(1+d*a,d*b)) u v :
  returns (d*t) (u,v) n <-> Nat.divide t (u*a+v*b) /\ Nat.divide t (v*a+(u+v)*b).
Proof.
  assert (id : seed_action (u,v) (1,0)=(u,v)) by (unfold seed_action; cbn [fst snd]; f_equal; ring).
  assert (state : orbit next (u,v) n=(u+d*(u*a+v*b),v+d*(v*a+(u+v)*b))).
  { rewrite <- id at 1. rewrite seed_superposition,block. unfold seed_action; cbn [fst snd]; f_equal; ring. }
  assert (cancel : forall c z, (c+d*z) mod (d*t)=c mod (d*t) <-> Nat.divide t z).
  { intros c z. rewrite <- (Nat.mul_divide_cancel_l t z d ltac:(lia)).
    replace (d*z) with ((c+d*z)-c) at 2 by lia.
    rewrite <- (mod_eq_gap (d*t) c (c+d*z) ltac:(lia)). intuition congruence. }
  unfold returns. rewrite <- residue_orbit,state. unfold residue; cbn [fst snd].
  split.
  - intro eq. injection eq as x y. exact (conj (proj1 (cancel u _) x) (proj1 (cancel v _) y)).
  - intros [x y]. f_equal; [apply (proj2 (cancel u _)), x|apply (proj2 (cancel v _)), y].
Qed.

Theorem seed_lift_return_equivalence d t m n (hd : 1<d) (ht : 0<t) (factor : Nat.divide (t*m) d)
  (base : returns d (0,1) n) u v :
  returns (d*t*m) (u,v) (n*t) <-> returns (d*m) (u,v) n.
Proof.
  destruct (block_coefficients d n hd base) as (a & b & block).
  destruct (block_expansion d n a b block t) as (r & s & eq).
  destruct factor as [h dh].
  assert (lifted : orbit next (1,0) (n*t)=(1+(d*t)*(a+m*(h*r)),(d*t)*(b+m*(h*s)))).
  { rewrite eq,dh. f_equal; ring. }
  assert (linear : forall i j, Nat.divide m (i*(a+m*(h*r))+j*(b+m*(h*s))) <-> Nat.divide m (i*a+j*b)).
  { intros i j. replace (i*(a+m*(h*r))+j*(b+m*(h*s))) with (i*a+j*b+(i*h*r+j*h*s)*m) by ring.
    now rewrite <- !Nat.Lcm0.mod_divide, Nat.Div0.mod_add. }
  rewrite (seed_block_return_test (d*t) m (n*t) _ _ ltac:(nia) lifted),
    (seed_block_return_test d m n a b ltac:(lia) block). now rewrite !linear.
Qed.

Theorem seed_return_tower d t m n (hd : 1<d) (ht : 0<t) (factor : Nat.divide (t*m) d)
  (base : returns d (0,1) n) u v j :
  returns (d*t^j*m) (u,v) (n*t^j) <-> returns (d*m) (u,v) n.
Proof.
  assert (divides : Nat.divide t d) by (eapply Nat.divide_trans; [apply (Nat.divide_factor_l t m)|exact factor]).
  induction j as [|j ih]; [now rewrite Nat.pow_0_r,!Nat.mul_1_r|].
  rewrite Nat.pow_succ_r', (Nat.mul_comm t (t^j)), !Nat.mul_assoc.
  assert (lower : 1<d*t^j) by (pose proof (Nat.pow_nonzero t j ltac:(lia)); nia).
  rewrite (seed_lift_return_equivalence (d*t^j) t m (n*t^j) lower ht
    (Nat.divide_mul_l _ _ _ factor) (return_lift_power d t n hd ht divides base j)).
  exact ih.
Qed.

Theorem lucas_fivefold_period d p (hd : 0<d) (old : exact_period d (0,1) p)
  (hit : returns (d*5) (2,1) p) : exact_period (d*5) (2,1) p.
Proof.
  split; [exact (proj1 old)|]. intro n; split.
  - intro hn. pose proof (lucas_return_reduced (d*5) n ltac:(nia) hn) as low.
    assert (g : Nat.gcd (d*5) 5=5) by (apply Nat.divide_antisym; [apply Nat.gcd_divide_r|apply Nat.gcd_greatest; [apply Nat.divide_factor_r|apply Nat.divide_refl]]).
    rewrite g,Nat.div_mul in low by lia. now apply old.
  - intros [k ->]. rewrite (Nat.mul_comm k p). now apply return_multiple.
Qed.

Theorem lucas_five_powers j : exact_period (5^(j+1)) (2,1) (4*5^j).
Proof.
  destruct j as [|[|j]].
  - exact lucas_period_five.
  - apply (lucas_fivefold_period 5 20); [lia|exact pisano_five|reflexivity].
  - assert (old : exact_period (25*5^j) (0,1) (100*5^j)).
    { apply full_lift_tower; [lia|lia|apply Nat.divide_refl|exact pisano_twenty_five|exact pisano_one_twenty_five]. }
    assert (base : returns 25 (0,1) 100) by (apply pisano_twenty_five,Nat.divide_refl).
    assert (initial : returns (25*5) (2,1) 100) by (apply returnsb_spec; vm_compute; reflexivity).
    assert (hit : returns (25*5^j*5) (2,1) (100*5^j)).
    { apply (seed_return_tower 25 5 5 100 ltac:(lia) ltac:(lia) (Nat.divide_refl _) base 2 1 j), initial. }
    replace (S (S j)+1) with (S (S (S j))) by lia. rewrite !Nat.pow_succ_r'.
    replace (5*(5*(5*5^j))) with (25*5^j*5) by ring.
    replace (4*(5*(5*5^j))) with (100*5^j) by ring.
    apply lucas_fivefold_period; [pose proof (Nat.pow_nonzero 5 j ltac:(lia)); nia|exact old|exact hit].
Qed.

Theorem lucas_decimal_power_exact j : exact_period (10^(j+3)) (2,1) (300*10^j).
Proof.
  assert (small : exact_period 200 (0,1) 300) by exact (exact_period_lcm _ _ _ _ _ pisano_eight pisano_twenty_five).
  assert (large : exact_period (200*10) (0,1) (300*10)) by
    exact (exact_period_lcm _ _ _ _ _ (pisano_two_powers 3) pisano_one_twenty_five).
  assert (old : exact_period (200*10^j) (0,1) (300*10^j)).
  { apply full_lift_tower; [lia|lia|exists 2; reflexivity|exact small|exact large]. }
  assert (base : returns 200 (0,1) 300) by (apply small,Nat.divide_refl).
  assert (eight : returns 8 (2,1) 300).
  { apply (proj1 (fib_return_universal 8 300)), pisano_eight. exists 25; reflexivity. }
  assert (five : returns 125 (2,1) 300).
  { apply (proj2 (lucas_five_powers 2)). exists 3; reflexivity. }
  assert (initial : returns (200*5) (2,1) 300) by exact (proj2 (return_lcm 8 125 (2,1) 300) (conj eight five)).
  assert (factor : Nat.divide (10*5) 200) by (exists 4; reflexivity).
  assert (hit : returns (200*10^j*5) (2,1) (300*10^j)).
  { apply (seed_return_tower 200 10 5 300 ltac:(lia) ltac:(lia) factor base 2 1 j), initial. }
  replace (10^(j+3)) with (200*10^j*5) by (rewrite Nat.pow_add_r; change (200*10^j*5=10^j*1000); ring).
  apply lucas_fivefold_period; [pose proof (Nat.pow_nonzero 10 j ltac:(lia)); nia|exact old|exact hit].
Qed.

Definition seed_term x n := fst (orbit next x n).

Theorem seed_sequence_shift_iff d s x :
  (forall n, seed_term x (s+n) mod d=seed_term x n mod d) <-> returns d x s.
Proof.
  split.
  - intro shift. unfold returns. rewrite <- residue_orbit. unfold residue. f_equal.
    + specialize (shift 0). now rewrite Nat.add_0_r in shift.
    + specialize (shift 1). rewrite Nat.add_1_r in shift. exact shift.
  - intros ret n. pose proof (return_shift (step d) (residue d x) s n ret) as eq.
    rewrite <- !residue_orbit in eq. exact (f_equal fst eq).
Qed.

Theorem lucas_decimal_width_exact j : exact_period (10^(j+1)) (2,1) (decimal_period (j+1)/5).
Proof.
  destruct j as [|[|k]].
  - exact lucas_decimal_period.
  - assert (four : exact_period 4 (2,1) 6) by
      (apply (lucas_period_coprime_five 4 6 ltac:(lia) eq_refl), pisano_four).
    exact (exact_period_lcm _ _ _ _ _ four (lucas_five_powers 1)).
  - replace (S (S k)+1) with (S (S (S k))) by lia. cbn [decimal_period].
    replace (1500*10^k) with ((300*10^k)*5) by ring. rewrite Nat.div_mul by lia.
    replace (S (S (S k))) with (k+3) by lia. exact (lucas_decimal_power_exact k).
Qed.

Theorem lucas_decimal_shift j s :
  (forall n, seed_term (2,1) (s+n) mod (10^(j+1))=seed_term (2,1) n mod (10^(j+1))) <->
  Nat.divide (decimal_period (j+1)/5) s.
Proof. rewrite seed_sequence_shift_iff. exact (proj2 (lucas_decimal_width_exact j) s). Qed.

Definition return_gcd n := Nat.gcd (fib n) (fib (S n)-1).

Local Lemma delay_fib_pos n : 0<fib (S n).
Proof.
  assert (pos : forall k, 0<snd (fibs k)).
  { induction k as [|k ih]; [simpl; lia|]. cbn [fibs]. destruct (fibs k) as [a b]; cbn in *; lia. }
  unfold fib. cbn [fibs]. specialize (pos n). destruct (fibs n); exact pos.
Qed.

Theorem return_gcd_test d n : returns d (0,1) n <-> Nat.divide d (return_gcd n).
Proof.
  unfold returns,return_gcd. rewrite <- residue_orbit,fib_pair. unfold residue; cbn [fst snd].
  rewrite Nat.Div0.mod_0_l. pose proof (mod_eq_gap d 1 (fib (S n)) (delay_fib_pos n)) as cmp.
  split.
  - intro eq. injection eq as x y. apply Nat.gcd_greatest; [now apply Nat.Lcm0.mod_divide|apply cmp; symmetry; exact y].
  - intro h. f_equal.
    + apply Nat.Lcm0.mod_divide. eapply Nat.divide_trans; [exact h|apply Nat.gcd_divide_l].
    + symmetry. apply cmp. eapply Nat.divide_trans; [exact h|apply Nat.gcd_divide_r].
Qed.

Theorem return_gcd_positive n (hn : 0<n) : 0<return_gcd n.
Proof.
  destruct n as [|n]; [lia|]. unfold return_gcd. pose proof (delay_fib_pos n).
  destruct (Nat.eq_dec (Nat.gcd (fib (S n)) (fib (S (S n))-1)) 0) as [z|nz]; [apply Nat.gcd_eq_0_l in z|]; lia.
Qed.

Fixpoint division_depth t fuel q :=
  match fuel with 0 => 0 | S k => if q mod t =? 0 then S (division_depth t k (q/t)) else 0 end.

Theorem power_depth_test t q (ht : 1<t) (hq : 0<q) k :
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

Definition retention_cutoff d t p := let q:=return_gcd p/d in division_depth t q q.

Theorem tower_retention_test d t p (hd : 0<d) (ht : 1<t) (old : exact_period d (0,1) p) j :
  returns (d*t^j) (0,1) p <-> j<=retention_cutoff d t p.
Proof.
  assert (div : Nat.divide d (return_gcd p)) by (apply return_gcd_test,old,Nat.divide_refl).
  assert (eq : return_gcd p=d*(return_gcd p/d)) by (apply Nat.Div0.div_exact; now apply Nat.Lcm0.mod_divide).
  pose proof (return_gcd_positive p (proj1 old)).
  unfold retention_cutoff. rewrite <- power_depth_test by nia.
  rewrite return_gcd_test,eq at 1. apply Nat.mul_divide_cancel_l; lia.
Qed.

Theorem tower_period_from_cutoff d t p e (hd : 1<d) (prime : prime_factor t) (square : Nat.divide (t*t) d)
  (old : exact_period d (0,1) p) (last : returns (d*t^e) (0,1) p) (miss : ~returns (d*t^e*t) (0,1) p)
  j : exact_period (d*t^j) (0,1) (p*t^(j-e)).
Proof.
  assert (kept : exact_period (d*t^e) (0,1) p).
  { apply (period_retained_iff _ _ p _ (Nat.divide_factor_l _ _) old),last. }
  destruct (le_dec j e) as [le|after].
  - replace (j-e) with 0 by lia. rewrite Nat.pow_0_r,Nat.mul_1_r.
    apply (period_retained_iff _ _ p _ (Nat.divide_factor_l _ _) old).
    apply (return_project (d*t^j) (d*t^e)); [|exact last].
    exists (t^(e-j)). replace e with (j+(e-j)) at 1 by lia. rewrite Nat.pow_add_r. ring.
  - assert (ht : 1<t) by exact (proj1 prime).
    assert (lower : 1<d*t^e) by (pose proof (Nat.pow_nonzero t e ltac:(lia)); nia).
    assert (sq : Nat.divide (t*t) (d*t^e)) by now apply Nat.divide_mul_l.
    assert (fac : Nat.divide t (d*t^e)) by (eapply Nat.divide_trans; [apply (Nat.divide_factor_l t t)|exact sq]).
    pose proof (prime_lift_test _ _ _ lower prime fac kept miss) as next_period.
    pose proof (full_lift_tower (d*t^e) t p lower ltac:(lia) sq kept next_period (j-e)) as up.
    rewrite <- Nat.mul_assoc, <- Nat.pow_add_r in up. replace (e+(j-e)) with j in up by lia. exact up.
Qed.

Theorem prime_tower_period d t p (hd : 1<d) (prime : prime_factor t) (square : Nat.divide (t*t) d)
  (old : exact_period d (0,1) p) j :
  exact_period (d*t^j) (0,1) (p*t^(j-retention_cutoff d t p)).
Proof.
  set (e:=retention_cutoff d t p). pose proof (tower_retention_test d t p ltac:(lia) (proj1 prime) old) as test.
  fold e in test. apply tower_period_from_cutoff; try assumption.
  - apply test; lia.
  - intro hn. assert (miss : returns (d*t^(S e)) (0,1) p).
    { rewrite Nat.pow_succ_r', (Nat.mul_comm t (t^e)), Nat.mul_assoc. exact hn. }
    apply test in miss. lia.
Qed.

Theorem retention_cutoff_unique d t p (hd : 0<d) (ht : 1<t) (old : exact_period d (0,1) p) e :
  (returns (d*t^e) (0,1) p /\ ~returns (d*t^(S e)) (0,1) p) <-> e=retention_cutoff d t p.
Proof. rewrite !(tower_retention_test d t p hd ht old). lia. Qed.

Theorem prime_power_tail t p (prime : prime_factor t) (old : exact_period (t*t) (0,1) p) j :
  exact_period (t^(j+2)) (0,1) (p*t^(j-retention_cutoff (t*t) t p)).
Proof.
  replace (t^(j+2)) with ((t*t)*t^j) by (rewrite Nat.pow_add_r; cbn [Nat.pow]; ring).
  apply prime_tower_period; [destruct prime; nia|exact prime|apply Nat.divide_refl|exact old].
Qed.

Theorem delayed_doubling_certificate : return_gcd 24=144 /\ retention_cutoff 12 2 24=2.
Proof. split; vm_compute; reflexivity. Qed.

Theorem delayed_doubling_example j : exact_period (12*2^j) (0,1) (24*2^(j-2)).
Proof.
  rewrite <- (proj2 delayed_doubling_certificate).
  apply prime_tower_period; [lia| |exists 3; reflexivity|exact pisano_twelve].
  split; [lia|]. intros k h. pose proof (Nat.divide_pos_le k 2 ltac:(lia) h).
  apply Nat.Lcm0.mod_divide in h. destruct k as [|[|[|k]]]; cbn in *; lia.
Qed.

Theorem seed_return_gcd d (hd : 0<d) x m n :
  returns d x (Nat.gcd m n) <-> returns d x m /\ returns d x n.
Proof.
  destruct (bounded_exact_period d hd x) as (p & pos & bound & test).
  unfold returns. rewrite !test. split.
  - intro h. split; eapply Nat.divide_trans; [exact h|apply Nat.gcd_divide_l|exact h|apply Nat.gcd_divide_r].
  - intros [hm hn]. now apply Nat.gcd_greatest.
Qed.

Theorem return_gcd_index_divides m n (div : Nat.divide m n) : Nat.divide (return_gcd m) (return_gcd n).
Proof.
  destruct div as [k ->]. apply return_gcd_test. rewrite (Nat.mul_comm k m).
  apply return_multiple,return_gcd_test,Nat.divide_refl.
Qed.

Theorem return_gcd_strong m n : return_gcd (Nat.gcd m n)=Nat.gcd (return_gcd m) (return_gcd n).
Proof.
  apply Nat.divide_antisym.
  - apply Nat.gcd_greatest; apply return_gcd_index_divides; [apply Nat.gcd_divide_l|apply Nat.gcd_divide_r].
  - set (d:=Nat.gcd (return_gcd m) (return_gcd n)).
    destruct (Nat.eq_dec d 0) as [zero|nz].
    + unfold d in zero. pose proof (Nat.gcd_eq_0_l _ _ zero) as a. pose proof (Nat.gcd_eq_0_r _ _ zero) as b.
      assert (at_zero : forall k, return_gcd k=0 -> k=0).
      { intros k z. destruct k; [reflexivity|]. pose proof (return_gcd_positive (S k) ltac:(lia)); lia. }
      rewrite (at_zero _ a), (at_zero _ b). apply Nat.divide_0_r.
    + apply return_gcd_test,seed_return_gcd; [lia|]. split; apply return_gcd_test;
        [apply Nat.gcd_divide_l|apply Nat.gcd_divide_r].
Qed.

Theorem odd_return_gcd k : return_gcd (S (2*k))=(if S (2*k) mod 3 =? 0 then 2 else 1).
Proof.
  set (n:=S (2*k)). set (g:=return_gcd n).
  assert (ret : returns g (0,1) n) by (apply return_gcd_test,Nat.divide_refl).
  assert (div : Nat.divide g 2).
  { apply (odd_hit_double_obstruction g k); [apply Nat.gcd_divide_l|apply return_multiple,ret]. }
  pose proof (Nat.divide_pos_le g 2 ltac:(lia) div) as bound.
  assert (pos : 0<g) by (apply return_gcd_positive; unfold n; lia).
  assert (two : Nat.divide 2 g <-> Nat.divide 3 n).
  { unfold g. rewrite <- return_gcd_test. exact (proj2 pisano_two n). }
  destruct (Nat.eqb_spec (n mod 3) 0) as [yes|no].
  - apply Nat.Lcm0.mod_divide,two in yes. destruct yes as [v hv]; lia.
  - assert (g<>2).
    { intro eq. apply no, Nat.Lcm0.mod_divide,two. rewrite eq. apply Nat.divide_refl. }
    lia.
Qed.

Theorem divisor_cover_period_test d p x (hd : 0<d) (hp : 0<p) (cut : nat -> Prop)
  (small : forall k, cut k -> 0<k /\ k<p)
  (cover : forall r, Nat.divide r p -> r<p -> exists k, cut k /\ Nat.divide r k) :
  exact_period d x p <-> returns d x p /\ forall k, cut k -> ~returns d x k.
Proof.
  split.
  - intros [_ test]. split; [apply test,Nat.divide_refl|].
    intros k hk hit. apply test in hit. destruct (small k hk).
    pose proof (Nat.divide_pos_le p k ltac:(lia) hit); lia.
  - intros [hit miss]. destruct (bounded_exact_period d hd x) as (r & hr & _ & test).
    assert (div : Nat.divide r p) by now apply test.
    assert (r=p).
    { destruct (Nat.eq_dec r p); [assumption|]. pose proof (Nat.divide_pos_le r p hp div).
      destruct (cover r div ltac:(lia)) as (k & hk & rk). exfalso. apply (miss k hk),test,rk. }
    now subst p.
Qed.

Local Lemma inverse_prime_divisor s (hs : 1<s) : exists t, prime_factor t /\ Nat.divide t s.
Proof.
  set (P:=fun k => 1<k /\ Nat.divide k s).
  assert (dec : forall k, {P k}+{~P k}).
  { intro k. unfold P. destruct (lt_dec 1 k), (Nat.eq_dec (s mod k) 0).
    - left; split; [assumption|now apply Nat.Lcm0.mod_divide].
    - right; intros [_ h]; apply n,Nat.Lcm0.mod_divide,h.
    - right; tauto.
    - right; tauto. }
  destruct (least_positive P dec s) as (t & pos & _ & [gt fac] & least).
  { exists s. unfold P. repeat split; try lia; apply Nat.divide_refl. }
  exists t. split; [split; [exact gt|]|exact fac].
  intros k kt. destruct (Nat.eq_dec k 1); [auto|right].
  assert (upper:=Nat.divide_pos_le k t pos kt).
  assert (lower : 1<k) by (destruct kt as [z hz]; nia).
  assert (P k) by (split; [exact lower|eapply Nat.divide_trans; eauto]).
  specialize (least k ltac:(lia) H); lia.
Qed.

Theorem prime_index_period_test d p x (hd : 0<d) (hp : 0<p) :
  exact_period d x p <-> returns d x p /\ forall k t, prime_factor t -> p=k*t -> ~returns d x k.
Proof.
  set (cut:=fun k => exists t, prime_factor t /\ p=k*t).
  assert (small : forall k, cut k -> 0<k /\ k<p).
  { intros k (t & [gt _] & eq); split; nia. }
  assert (cover : forall r, Nat.divide r p -> r<p -> exists k, cut k /\ Nat.divide r k).
  { intros r [s eq] lt. destruct (inverse_prime_divisor s ltac:(nia)) as (t & pr & w & hw).
    exists (r*w). split; [exists t; split; [exact pr|nia]|apply Nat.divide_factor_l]. }
  rewrite (divisor_cover_period_test d p x hd hp cut small cover). unfold cut. firstorder.
Qed.

Theorem inverse_period_sieve d p (hd : 0<d) (hp : 0<p) :
  exact_period d (0,1) p <-> Nat.divide d (return_gcd p) /\
    forall k t, prime_factor t -> p=k*t -> ~Nat.divide d (return_gcd k).
Proof.
  rewrite (prime_index_period_test d p _ hd hp),return_gcd_test.
  split; intros [hit miss]; split; [exact hit| |exact hit|]; intros k t pr eq ret;
    apply (miss k t pr eq),return_gcd_test,ret.
Qed.

Theorem period_modulus_interval a b p (per : exact_period a (0,1) p)
  (ab : Nat.divide a b) (upper : Nat.divide b (return_gcd p)) : exact_period b (0,1) p.
Proof. apply (period_retained_iff _ _ _ _ ab per),return_gcd_test,upper. Qed.

Theorem maximal_period_modulus d p (per : exact_period d (0,1) p) :
  Nat.divide d (return_gcd p) /\ exact_period (return_gcd p) (0,1) p.
Proof.
  assert (fac : Nat.divide d (return_gcd p)) by (apply return_gcd_test,per,Nat.divide_refl).
  split; [exact fac|]. apply (period_modulus_interval d); auto using Nat.divide_refl.
Qed.

Theorem realizable_period_test p (hp : 0<p) :
  (exists d, 0<d /\ exact_period d (0,1) p) <->
  forall k t, prime_factor t -> p=k*t -> return_gcd k <> return_gcd p.
Proof.
  pose proof (return_gcd_positive p hp) as pos.
  pose proof (inverse_period_sieve _ p pos hp) as crit. split.
  - intros (d & _ & per) k t pr eq same.
    destruct (proj1 crit (proj2 (maximal_period_modulus d p per))) as [_ miss].
    apply (miss k t pr eq). rewrite same. apply Nat.divide_refl.
  - intro diff. exists (return_gcd p). split; [exact pos|]. apply crit. split; [apply Nat.divide_refl|].
    intros k t pr eq back. apply (diff k t pr eq), Nat.divide_antisym; [|exact back].
    apply return_gcd_index_divides. exists t; nia.
Qed.

Theorem period_24_seed_test d x (hd : 0<d) :
  exact_period d x 24 <-> returns d x 24 /\ ~returns d x 12 /\ ~returns d x 8.
Proof.
  set (cut:=fun k => k=12 \/ k=8).
  assert (small : forall k, cut k -> 0<k /\ k<24) by (unfold cut; intros; lia).
  assert (cover : forall r, Nat.divide r 24 -> r<24 -> exists k, cut k /\ Nat.divide r k).
  { intros r div lt. assert (test : forallb (fun i => (negb (24 mod i =? 0) ||
      ((12 mod i =? 0) || (8 mod i =? 0)))%bool) (seq 0 24)=true) by reflexivity.
    rewrite forallb_forall in test. specialize (test r ltac:(apply in_seq; lia)).
    apply Nat.Lcm0.mod_divide in div. rewrite div in test. change (((12 mod r =? 0) || (8 mod r =? 0))%bool=true) in test.
    apply Bool.orb_true_iff in test as [h|h]; apply Nat.eqb_eq, Nat.Lcm0.mod_divide in h.
    - exists 12; split; [left; reflexivity|exact h].
    - exists 8; split; [right; reflexivity|exact h]. }
  rewrite (divisor_cover_period_test d 24 x hd ltac:(lia) cut small cover).
  unfold cut. split.
  - intros [hit miss]; split; [exact hit|split; apply miss; auto].
  - intros [hit [a b]]. split; [exact hit|]. intro k; intros [h|h]; subst k; assumption.
Qed.

Theorem period_24_divisors d (hd : 0<d) : exact_period d (0,1) 24 <->
  Nat.divide d 144 /\ ~Nat.divide d 8 /\ ~Nat.divide d 3.
Proof.
  rewrite (period_24_seed_test _ _ hd), !return_gcd_test, (proj1 delayed_doubling_certificate).
  replace (return_gcd 12) with 8 by reflexivity. replace (return_gcd 8) with 3 by reflexivity. reflexivity.
Qed.

Theorem period_24_classification d (hd : 0<d) : exact_period d (0,1) 24 <->
  In d (6::9::12::16::18::24::36::48::72::144::nil).
Proof.
  set (keep:=fun i => ((144 mod i =? 0) && negb (8 mod i =? 0) && negb (3 mod i =? 0))%bool).
  assert (list_eq : filter keep (seq 1 144)=6::9::12::16::18::24::36::48::72::144::nil) by reflexivity.
  rewrite (period_24_divisors d hd), <- list_eq, filter_In, in_seq.
  unfold keep. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !Nat.eqb_neq, Nat.eqb_eq.
  rewrite !Nat.Lcm0.mod_divide. split; [intros [fac [a b]]|tauto].
  pose proof (Nat.divide_pos_le d 144 ltac:(lia) fac). intuition lia.
Qed.

Theorem odd_period_pairs d k (hd : 0<d) :
  exact_period d (0,1) (S (2*k)) <-> (d=1 /\ k=0) \/ (d=2 /\ k=1).
Proof.
  assert (one : exact_period 1 (0,1) 1) by (apply seed_period_one_iff; split; apply Nat.divide_1_l).
  split.
  - intro per. pose proof (proj1 (maximal_period_modulus _ _ per)) as fac.
    pose proof (Nat.divide_pos_le _ _ (return_gcd_positive (S (2*k)) ltac:(lia)) fac) as bound.
    rewrite odd_return_gcd in bound. assert (d=1 \/ d=2) by (destruct (S (2*k) mod 3 =? 0); lia).
    destruct H; subst d.
    + pose proof (exact_period_unique _ _ _ _ per one); left; lia.
    + pose proof (exact_period_unique _ _ _ _ per pisano_two); right; lia.
  - intros [[-> ->]|[-> ->]]; [exact one|exact pisano_two].
Qed.

Local Lemma half_fib_le n : fib n<=fib (S n).
Proof. destruct n; [cbv; lia|rewrite fib_step; lia]. Qed.

Local Lemma half_seed_state x n :
  orbit next x n=seed_action x (fib (S n)-fib n,fib n).
Proof.
  assert (basis : orbit next (1,0) n=(fib (S n)-fib n,fib n)).
  { destruct n; [reflexivity|]. replace (S n) with (1+n) at 1 by lia. rewrite orbit_add.
    change (orbit next (0,1) n=(fib (S (S n))-fib (S n),fib (S n))). rewrite fib_pair,fib_step. f_equal; lia. }
  assert (id : seed_action x (1,0)=x) by (destruct x; unfold seed_action; cbn; f_equal; lia).
  now rewrite <- basis, <- seed_superposition, id.
Qed.

Theorem lucas_half_trace n : fst (orbit next (2,1) n)=2*fib (S n)-fib n.
Proof. rewrite half_seed_state. unfold seed_action; cbn [fst snd]. pose proof (half_fib_le n); lia. Qed.

Theorem doubling_coordinates n :
  fib (2*n)=fib n*fst (orbit next (2,1) n) /\ fib (S (2*n))=fib (S n)^2+fib n^2.
Proof.
  assert (idx : 2*n=n+n) by lia.
  pose proof (fib_pair (2*n)) as pair_eq.
  rewrite idx,orbit_add,fib_pair,half_seed_state in pair_eq.
  unfold seed_action in pair_eq; cbn [fst snd] in pair_eq. injection pair_eq as left_eq right_eq.
  rewrite lucas_half_trace,idx, <- left_eq, <- right_eq. pose proof (half_fib_le n) as le.
  set (a:=fib n) in *. set (b:=fib (S n)) in *. set (c:=b-a).
  assert (eq : b=c+a) by (unfold c; lia).
  replace (2*b-a) with (a+2*c) by lia. fold c. rewrite eq. split; cbn [Nat.pow]; ring.
Qed.

Local Lemma half_coprime n : Nat.gcd (fib n) (fib (S n))=1.
Proof.
  induction n as [|n ih]; [reflexivity|]. rewrite fib_step,Nat.gcd_add_diag_r,Nat.gcd_comm; exact ih.
Qed.

Local Lemma half_even_factor a b (le : a<=b) (cass : b^2=a*(a+b)+1) :
  Nat.gcd (2*b-a) (b+2*a)=1.
Proof.
  set (g:=Nat.gcd (2*b-a) (b+2*a)).
  assert (x : Nat.divide g (a*(2*b-a))) by (apply Nat.divide_mul_r,Nat.gcd_divide_l).
  assert (y : Nat.divide g ((b-a)*(b+2*a))) by (apply Nat.divide_mul_r,Nat.gcd_divide_r).
  assert (diff : (b-a)*(b+2*a)-a*(2*b-a)=1).
  { set (c:=b-a). assert (eq : b=c+a) by (unfold c; lia).
    replace (2*b-a) with (a+2*c) by lia. rewrite eq in cass |- *. cbn [Nat.pow] in cass. nia. }
  apply Nat.divide_1_r. rewrite <- diff. now apply Nat.divide_sub_r.
Qed.

Theorem return_gcd_four_mul k : return_gcd (2*(2*k))=fib (2*k).
Proof.
  destruct (doubling_coordinates (2*k)) as [even odd]. rewrite lucas_half_trace in even.
  pose proof (proj1 (cassini_even_odd k)) as cass. rewrite fib_step in cass.
  set (a:=fib (2*k)) in *. set (b:=fib (S (2*k))) in *.
  assert (le : a<=b) by apply half_fib_le.
  unfold return_gcd. rewrite even,odd. assert (prod : b^2+a^2-1=a*(b+2*a)).
  { clear -cass. clearbody a b. cbn [Nat.pow] in *. nia. }
  rewrite prod.
  rewrite Nat.gcd_mul_mono_l, (half_even_factor _ _ le cass). lia.
Qed.

Theorem return_gcd_four_plus_two k :
  return_gcd (2*S (2*k))=fst (orbit next (2,1) (S (2*k))).
Proof.
  set (n:=S (2*k)). destruct (doubling_coordinates n) as [even odd].
  rewrite lucas_half_trace in even |- *. pose proof (proj2 (cassini_even_odd k)) as cass.
  change (fib n*fib (S (S n))=fib (S n)^2+1) in cass. rewrite (fib_step n) in cass. pose proof (half_fib_le n).
  set (a:=fib n) in *. set (b:=fib (S n)) in *.
  unfold return_gcd. rewrite even,odd.
  replace (b^2+a^2-1) with (b*(2*b-a)).
  2:{ set (c:=b-a). assert (eq : b=c+a) by (unfold c; lia).
      replace (2*b-a) with (a+2*c) by lia. rewrite eq in cass |- *. cbn [Nat.pow] in *; nia. }
  assert (cp : Nat.gcd a b=1) by apply half_coprime. rewrite Nat.gcd_mul_mono_r, cp; lia.
Qed.

Definition half_return_factor n :=
  if n mod 2 =? 1 then (if n mod 3 =? 0 then 2 else 1)
  else if n/2 mod 2 =? 0 then fib (n/2) else fst (orbit next (2,1) (n/2)).

Theorem return_gcd_closed_form n : return_gcd n=half_return_factor n.
Proof.
  pose proof (Nat.div_mod n 2 ltac:(lia)) as decomp. pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
  pose proof (Nat.div_mod (n/2) 2 ltac:(lia)) as next. pose proof (Nat.mod_upper_bound (n/2) 2 ltac:(lia)).
  rewrite Nat.Div0.div_div in next. change (2*2) with 4 in next.
  unfold half_return_factor. destruct (Nat.eqb_spec (n mod 2) 1).
  - replace n with (S (2*(n/2))) at 1 by lia. rewrite odd_return_gcd.
    replace (S (2*(n/2))) with n by lia. reflexivity.
  - destruct (Nat.eqb_spec (n/2 mod 2) 0).
    + replace n with (2*(2*(n/4))) at 1 by lia. rewrite return_gcd_four_mul. f_equal; lia.
    + replace n with (2*S (2*(n/4))) at 1 by lia. rewrite return_gcd_four_plus_two.
      replace (S (2*(n/4))) with (n/2) by lia. reflexivity.
Qed.

Theorem half_index_return_test d n : returns d (0,1) n <-> Nat.divide d (half_return_factor n).
Proof. rewrite return_gcd_test,return_gcd_closed_form; reflexivity. Qed.

Theorem first_half_period_test d n x (hd : 0<d) (hn : 0<n) (hit : returns d x (2*n))
  (miss : forall r, 0<r -> r<=n -> ~returns d x r) : exact_period d x (2*n).
Proof.
  destruct (bounded_exact_period d hd x) as (r & hr & _ & test).
  destruct (proj1 (test (2*n)) hit) as [q eq].
  assert (same : r=2*n).
  { destruct (Nat.eq_dec r (2*n)); [assumption|]. assert (2<=q) by (destruct q as [|[|q]]; nia). exfalso. apply (miss r hr ltac:(nia)),test,Nat.divide_refl. }
  now rewrite <- same.
Qed.

Local Lemma half_fib_mono i n (le : i<=n) : fib i<=fib n.
Proof. induction le; [lia|]. pose proof (half_fib_le m); lia. Qed.

Local Lemma half_fib_divides d r (ret : returns d (0,1) r) : Nat.divide d (fib r).
Proof. eapply Nat.divide_trans; [apply return_gcd_test,ret|apply Nat.gcd_divide_l]. Qed.

Theorem fibonacci_half_exact_period k (hk : 2<=k) :
  exact_period (fib (2*k)) (0,1) (2*(2*k)).
Proof.
  set (n:=2*k). assert (hn : 4<=n) by (unfold n; lia).
  assert (bound : 2<=fib (n-1)).
  { change (fib 3 <=fib (n-1)). apply half_fib_mono; lia. }
  assert (strict : fib (n-1)<fib n).
  { replace n with (S (S (n-2))) at 2 by lia. rewrite fib_step.
    replace (S (n-2)) with (n-1) by lia.
    assert (0<fib (n-2)) by (replace (n-2) with (S (n-3)) by lia; apply delay_fib_pos); lia. }
  apply first_half_period_test; [lia|lia|apply return_gcd_test; unfold n; rewrite return_gcd_four_mul; apply Nat.divide_refl|].
  intros r hr le ret. destruct (Nat.eq_dec r n) as [->|diff].
  - assert (div : Nat.divide (fib n) (fib (S n)-1)).
    { eapply Nat.divide_trans; [apply return_gcd_test,ret|apply Nat.gcd_divide_r]. }
    assert (rec : fib (S n)=fib (n-1)+fib n).
    { replace n with (S (n-1)) at 1 by lia. rewrite fib_step. replace (S (n-1)) with n by lia. reflexivity. }
    assert (gap : Nat.divide (fib n) (fib (n-1)-1)).
    { replace (fib (n-1)-1) with ((fib (S n)-1)-fib n) by lia.
      apply Nat.divide_sub_r; auto using Nat.divide_refl. }
    pose proof (Nat.divide_pos_le (fib n) (fib (n-1)-1) ltac:(lia) gap); lia.
  - pose proof (half_fib_mono r (n-1) ltac:(lia)).
    assert (0<fib r) by (destruct r; [lia|apply delay_fib_pos]).
    pose proof (Nat.divide_pos_le _ _ H0 (half_fib_divides _ _ ret)); lia.
Qed.

Theorem lucas_half_exact_period k (hk : 1<=k) :
  exact_period (fst (orbit next (2,1) (S (2*k)))) (0,1) (2*S (2*k)).
Proof.
  set (n:=S (2*k)). assert (hn : 3<=n) by (unfold n; lia).
  assert (grow : fib n<fib (S n)).
  { destruct n as [|m]; [lia|]. rewrite fib_step.
    assert (0<fib m) by (destruct m; [lia|apply delay_fib_pos]); lia. }
  assert (big : fib n<fst (orbit next (2,1) n)) by (rewrite lucas_half_trace; lia).
  apply first_half_period_test; [lia|lia|apply return_gcd_test; unfold n; rewrite return_gcd_four_plus_two; apply Nat.divide_refl|].
  intros r hr le ret. pose proof (half_fib_mono r n le). assert (0<fib r) by (destruct r; [lia|apply delay_fib_pos]).
  pose proof (Nat.divide_pos_le _ _ H0 (half_fib_divides _ _ ret)); lia.
Qed.

Theorem fibonacci_period_spectrum p :
  (exists d, 0<d /\ exact_period d (0,1) p) <-> p=1 \/ p=3 \/ (6<=p /\ Nat.divide 2 p).
Proof.
  assert (one : exact_period 1 (0,1) 1) by (apply seed_period_one_iff; split; apply Nat.divide_1_l).
  pose proof (Nat.div_mod p 2 ltac:(lia)). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)).
  pose proof (Nat.div_mod p 4 ltac:(lia)). pose proof (Nat.mod_upper_bound p 4 ltac:(lia)).
  split.
  - intros (d & hd & per). pose proof (proj1 per) as hp.
    destruct (Nat.eq_dec (p mod 2) 1).
    + replace p with (S (2*(p/2))) in per by lia.
      apply odd_period_pairs in per; [lia|exact hd].
    + assert (unit : return_gcd p=1 -> p=1).
      { intro eq. pose proof (proj1 (maximal_period_modulus _ _ per)) as fac.
        rewrite eq in fac. apply Nat.divide_1_r in fac. subst d. eapply exact_period_unique; eauto. }
      assert (p<>2) by (intro e; subst p; specialize (unit eq_refl); lia).
      assert (p<>4) by (intro e; subst p; specialize (unit eq_refl); lia).
      right; right; split; [lia|apply Nat.Lcm0.mod_divide; lia].
  - intros [->|[->|[hp fac]]]; [exists 1; auto|exists 2; split; [lia|exact pisano_two]|].
    apply Nat.Lcm0.mod_divide in fac. destruct (Nat.eq_dec (p mod 4) 0).
    + assert (eq : 2*(2*(p/4))=p) by lia. exists (fib (2*(p/4))). split.
      * replace (2*(p/4)) with (S (2*(p/4)-1)) by lia. apply delay_fib_pos.
      * pose proof (fibonacci_half_exact_period (p/4) ltac:(lia)) as per. now rewrite eq in per.
    + assert (eq : 2*S (2*(p/4))=p) by lia. exists (fst (orbit next (2,1) (S (2*(p/4))))). split.
      * rewrite <- return_gcd_four_plus_two. apply return_gcd_positive; lia.
      * pose proof (lucas_half_exact_period (p/4) ltac:(lia)) as per. now rewrite eq in per.
Qed.

Theorem lucas_return_off_four d n (hd : 0<d) (off : ~Nat.divide 4 n) :
  returns d (2,1) n <-> returns d (0,1) n.
Proof.
  split.
  - intro hit. assert (miss : ~Nat.divide 5 d).
    { intro div. apply off, lucas_period_five, (return_project 5 d _ n div), hit. }
    assert (cop : Nat.gcd d 5=1).
    { destruct (proj2 prime_factor_five _ (Nat.gcd_divide_r d 5)) as [ok|eq]; [exact ok|].
      exfalso. apply miss. rewrite <- eq at 1; apply Nat.gcd_divide_l. }
    apply (lucas_return_coprime_five _ n hd cop),hit.
  - intro h. apply (proj1 (fib_return_universal d n) h (2,1)).
Qed.

Theorem lucas_four_step_coordinates k :
  orbit next (2,1) (4*k)=(2+5*fib (2*k)*fib (2*k),1+5*fib (2*k)*fib (S (2*k))).
Proof.
  induction k as [|k ih]; [reflexivity|].
  replace (4*S k) with (4*k+4) by lia. rewrite orbit_add,ih.
  replace (2*S k) with (S (S (2*k))) by lia. rewrite (fib_step (S (2*k))), (fib_step (2*k)).
  pose proof (proj1 (cassini_even_odd k)) as cass. rewrite fib_step in cass.
  clear ih. generalize dependent (fib (S (2*k))). generalize (fib (2*k)); intros a b cass.
  cbn [orbit]. unfold next. cbn [fst snd Nat.pow] in *. f_equal; nia.
Qed.

Theorem lucas_return_at_four d k : returns d (2,1) (4*k) <-> Nat.divide d (5*fib (2*k)).
Proof.
  unfold returns. rewrite <- residue_orbit, lucas_four_step_coordinates. unfold residue; cbn [fst snd].
  set (a:=fib (2*k)). set (b:=fib (S (2*k))).
  assert (gap : forall c z, (c+z) mod d=c mod d <-> Nat.divide d z).
  { intros c z. pose proof (mod_eq_gap d c (c+z) ltac:(lia)) as h.
    replace (c+z-c) with z in h by lia. split; intro hyp; [apply h; symmetry; exact hyp|symmetry; apply h,hyp]. }
  assert (cp : Nat.gcd a b=1) by apply half_coprime.
  split.
  - intro h. injection h as x y. apply (gap 2 (5*a*a)) in x. apply (gap 1 (5*a*b)) in y.
    pose proof (Nat.gcd_greatest _ _ _ x y) as fac. rewrite Nat.gcd_mul_mono_l,cp,Nat.mul_1_r in fac. exact fac.
  - intro fac. f_equal; [apply (gap 2 (5*a*a))|apply (gap 1 (5*a*b))]; apply Nat.divide_mul_l,fac.
Qed.

Definition lucas_return_factor n := if n mod 4 =? 0 then 5*return_gcd n else return_gcd n.

Theorem lucas_return_factor_test d n (hd : 0<d) : returns d (2,1) n <-> Nat.divide d (lucas_return_factor n).
Proof.
  unfold lucas_return_factor. destruct (Nat.eqb_spec (n mod 4) 0) as [four|off].
  - apply Nat.Lcm0.mod_divide in four as [k eq]. replace n with (4*k) by nia.
    rewrite lucas_return_at_four. replace (4*k) with (2*(2*k)) by lia. now rewrite return_gcd_four_mul.
  - rewrite lucas_return_off_four; [apply return_gcd_test|exact hd|]. intro div; apply off,Nat.Lcm0.mod_divide,div.
Qed.

Theorem lucas_fivefold_return_iff a n (ha : 0<a) :
  returns (5*a) (2,1) n <-> Nat.divide 4 n /\ returns a (0,1) n.
Proof.
  destruct (Nat.eq_dec (n mod 4) 0) as [eq|ne].
  - assert (four : Nat.divide 4 n) by now apply Nat.Lcm0.mod_divide.
    rewrite (lucas_return_factor_test (5*a) n ltac:(lia)), return_gcd_test.
    unfold lucas_return_factor. rewrite eq, Nat.eqb_refl, Nat.mul_divide_cancel_l by lia. tauto.
  - assert (miss : ~Nat.divide 4 n) by (intro div; apply ne,Nat.Lcm0.mod_divide,div).
    split; [|tauto]. intro hit. exfalso. apply miss, lucas_period_five.
    eapply return_project; [apply Nat.divide_factor_l|exact hit].
Qed.

Theorem lucas_fivefold_period_formula a p (ha : 0<a) (per : exact_period a (0,1) p) :
  exact_period (5*a) (2,1) (Nat.lcm 4 p).
Proof.
  split.
  - destruct (Nat.eq_dec (Nat.lcm 4 p) 0) as [z|ne]; [apply Nat.lcm_eq_0 in z; destruct per; lia|lia].
  - intro n. rewrite (lucas_fivefold_return_iff _ _ ha), (proj2 per).
    split; [intros [x y]; now apply Nat.lcm_least|].
    intro h; split; eapply Nat.divide_trans; [apply Nat.divide_lcm_l|exact h|apply Nat.divide_lcm_r|exact h].
Qed.

Theorem lucas_period_off_four d p (hd : 0<d) (off : ~Nat.divide 4 p) :
  exact_period d (2,1) p <-> exact_period d (0,1) p.
Proof.
  destruct (bounded_exact_period d hd (0,1)) as (q & hq & _ & ft).
  destruct (bounded_exact_period d hd (2,1)) as (r & hr & _ & lt).
  assert (fibp : exact_period d (0,1) q) by now split.
  assert (lucp : exact_period d (2,1) r) by now split.
  pose proof (seed_period_divides_pisano _ _ _ _ fibp lucp) as rq.
  assert (same : ~Nat.divide 4 r -> q=r).
  { intro miss. apply Nat.divide_antisym; [|exact rq]. apply ft, (lucas_return_off_four _ _ hd miss), lt,Nat.divide_refl. }
  split; intro per.
  - pose proof (exact_period_unique _ _ _ _ lucp per) as eq. subst r. specialize (same off). now subst q.
  - pose proof (exact_period_unique _ _ _ _ fibp per) as eq. subst q.
    assert (miss : ~Nat.divide 4 r) by (intro h; apply off; eapply Nat.divide_trans; eauto).
    specialize (same miss). now subst r.
Qed.

Theorem lucas_inverse_period_sieve d p (hd : 0<d) (hp : 0<p) :
  exact_period d (2,1) p <-> Nat.divide d (lucas_return_factor p) /\
    forall k t, prime_factor t -> p=k*t -> ~Nat.divide d (lucas_return_factor k).
Proof.
  rewrite (prime_index_period_test d p _ hd hp), (lucas_return_factor_test _ _ hd).
  split; intros [hit miss]; split; [exact hit| |exact hit|]; intros k t pr eq ret;
    apply (miss k t pr eq), (lucas_return_factor_test _ _ hd),ret.
Qed.

Theorem lucas_fourfold_witness k (hk : 2<=k) : exact_period (5*fib (2*k)) (2,1) (4*k).
Proof.
  assert (pos : 0<fib (2*k)) by (replace (2*k) with (S (2*k-1)) by lia; apply delay_fib_pos).
  pose proof (lucas_fivefold_period_formula _ _ pos (fibonacci_half_exact_period _ hk)) as per.
  assert (eq : Nat.lcm 4 (2*(2*k))=4*k).
  { apply Nat.divide_antisym.
    - apply Nat.lcm_least; [apply Nat.divide_factor_l|replace (2*(2*k)) with (4*k) by lia; apply Nat.divide_refl].
    - replace (4*k) with (2*(2*k)) by lia. apply Nat.divide_lcm_r. }
  now rewrite eq in per.
Qed.

Theorem lucas_period_spectrum p :
  (exists d, 0<d /\ exact_period d (2,1) p) <-> p=1 \/ p=3 \/ (4<=p /\ Nat.divide 2 p).
Proof.
  destruct (Nat.eq_dec (p mod 4) 0) as [eq|ne].
  - apply Nat.Lcm0.mod_divide in eq as [k eq].
    split.
    + intros (d & hd & [hp _]). right; right; split; [lia|exists (2*k); lia].
    + intro ok. destruct (Nat.eq_dec k 1).
      * replace p with 4 by lia. exists 5. split; [lia|exact lucas_period_five].
      * assert (hk : 2<=k) by lia. exists (5*fib (2*k)). split.
        -- assert (0<fib (2*k)) by (replace (2*k) with (S (2*k-1)) by lia; apply delay_fib_pos); lia.
        -- replace p with (4*k) by lia. now apply lucas_fourfold_witness.
  - assert (off : ~Nat.divide 4 p) by (intro h; apply ne,Nat.Lcm0.mod_divide,h).
    assert (shared : (exists d, 0<d /\ exact_period d (2,1) p) <-> exists d, 0<d /\ exact_period d (0,1) p).
    { split; intros (d & hd & per); exists d; split; [exact hd| |exact hd|]; now apply (lucas_period_off_four _ _ hd off). }
    rewrite shared,fibonacci_period_spectrum. split; [intuition lia|].
    intros [a|[b|[ge fac]]]; [tauto|tauto|]. destruct fac as [j eq]. right; right.
    assert (p<>4) by (intro ep; apply off; rewrite ep; apply Nat.divide_refl). split; [lia|exists j; exact eq].
Qed.

Theorem lucas_period_24_divisors d (hd : 0<d) : exact_period d (2,1) 24 <->
  Nat.divide d 720 /\ ~Nat.divide d 40 /\ ~Nat.divide d 15.
Proof.
  rewrite (period_24_seed_test _ _ hd), !(lucas_return_factor_test _ _ hd).
  replace (lucas_return_factor 24) with 720 by (vm_compute; reflexivity).
  replace (lucas_return_factor 12) with 40 by reflexivity. replace (lucas_return_factor 8) with 15 by reflexivity. reflexivity.
Qed.

Theorem lucas_period_24_classification d (hd : 0<d) : exact_period d (2,1) 24 <->
  In d (6::9::12::16::18::24::30::36::45::48::60::72::80::90::120::144::180::240::360::720::nil).
Proof.
  set (keep:=fun i => ((720 mod i =? 0) && negb (40 mod i =? 0) && negb (15 mod i =? 0))%bool).
  assert (vals : filter keep (seq 1 720)=6::9::12::16::18::24::30::36::45::48::60::72::80::90::120::144::180::240::360::720::nil)
    by (vm_compute; reflexivity).
  rewrite (lucas_period_24_divisors d hd), <- vals, filter_In, in_seq.
  unfold keep. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !Nat.eqb_neq, Nat.eqb_eq.
  rewrite !Nat.Lcm0.mod_divide. split; [intros [fac [a b]]|tauto].
  pose proof (Nat.divide_pos_le d 720 ltac:(lia) fac). intuition lia.
Qed.

Definition seed_content (x : pair) := Nat.gcd (fst x) (snd x).
Theorem seed_content_orbit x n : seed_content (orbit next x n)=seed_content x.
Proof.
  induction n as [|n ih]; [reflexivity|]. cbn [orbit]. rewrite <- ih.
  destruct (orbit next x n) as [a b]. unfold seed_content,next; cbn [fst snd].
  now rewrite Nat.gcd_add_diag_r,Nat.gcd_comm.
Qed.

Definition seed_weight (x : pair) := Nat.gcd (fst x+3*snd x) (5*snd x).
Local Lemma content_lucas_action a b : seed_content (seed_action (2,1) (a,b))=seed_weight (a,b).
Proof.
  unfold seed_content,seed_action,seed_weight; cbn [fst snd]. rewrite !Nat.mul_1_l.
  change (Nat.gcd (2*a+b) (a+3*b)=Nat.gcd (a+3*b) (5*b)).
  apply Nat.divide_antisym; apply Nat.gcd_greatest; try apply Nat.gcd_divide_r; try apply Nat.gcd_divide_l.
  - replace (5*b) with (2*(a+3*b)-(2*a+b)) by lia.
    apply Nat.divide_sub_r; [apply Nat.divide_mul_r,Nat.gcd_divide_r|apply Nat.gcd_divide_l].
  - replace (2*a+b) with (2*(a+3*b)-5*b) by lia.
    apply Nat.divide_sub_r; [apply Nat.divide_mul_r,Nat.gcd_divide_l|apply Nat.gcd_divide_r].
Qed.

Local Lemma seed_double_odd_identity a b u v (cass : v*v=u*(u+v)+1) :
  seed_action (seed_action (a,b) (u,v)) (u,v)=
  seed_sum (a,b) (scale_pair (2*u+v) (seed_action (a,b) (u,v))).
Proof.
  unfold seed_action,seed_sum,scale_pair; cbn [fst snd].
  pose proof (f_equal (Nat.mul a) cass). pose proof (f_equal (Nat.mul b) cass). f_equal; nia.
Qed.
Local Lemma seed_double_even_identity a b u v (cass : u*(u+v)=v*v+1) :
  next (seed_action (seed_action (a,b) (u,v)) (u,v)) =
  seed_sum (next (a,b)) (scale_pair v (seed_action (seed_action (2,1) (a,b)) (u,v))).
Proof.
  unfold next,seed_action,seed_sum,scale_pair; cbn [fst snd].
  pose proof (f_equal (Nat.mul a) cass). pose proof (f_equal (Nat.mul b) cass). f_equal; nia.
Qed.

Local Lemma seed_shift_return d n s x z (state : orbit next x n=seed_sum x (scale_pair s z)) :
  returns d x n <-> Nat.divide d (s*seed_content z).
Proof.
  assert (cancel : forall a v, (a+s*v) mod d=a mod d <-> Nat.divide d (s*v)).
  { intros a v. pose proof (mod_eq_gap d a (a+s*v) ltac:(lia)) as cmp.
    replace (a+s*v-a) with (s*v) in cmp by lia. split; intro hyp; [apply cmp; symmetry; exact hyp|symmetry; apply cmp,hyp]. }
  unfold returns. rewrite <- residue_orbit,state. destruct x as [a b], z as [u v].
  unfold residue,seed_sum,scale_pair,seed_content; cbn [fst snd]. rewrite <- Nat.gcd_mul_mono_l.
  split.
  - intro eq. injection eq as l r. apply Nat.gcd_greatest; [exact (proj1 (cancel a u) l)|exact (proj1 (cancel b v) r)].
  - intro hit. f_equal; apply cancel; eapply Nat.divide_trans; [exact hit|apply Nat.gcd_divide_l|exact hit|apply Nat.gcd_divide_r].
Qed.

Theorem seed_return_four_plus_two d k x :
  returns d x (2*S (2*k)) <-> Nat.divide d (fst (orbit next (2,1) (S (2*k)))*seed_content x).
Proof.
  destruct x as [a b]. set (m:=S (2*k)). set (v:=fib m). set (u:=fib (S m)-v).
  assert (add : fib (S m)=u+v) by (unfold u,v; pose proof (half_fib_le m); lia).
  assert (cass : v*v=u*(u+v)+1).
  { pose proof (proj2 (cassini_even_odd k)) as h.
    change (v*fib (S (S m))=fib (S m)^2+1) in h.
    rewrite (fib_step m),add in h. fold v in h. clear -h. clearbody u v. cbn [Nat.pow] in h. nia. }
  rewrite lucas_half_trace,add. fold v. replace (2*(u+v)-v) with (2*u+v) by lia.
  rewrite <- (seed_content_orbit (a,b) m). apply seed_shift_return.
  replace (2*m) with (m+m) by lia. rewrite orbit_add,!half_seed_state. apply seed_double_odd_identity,cass.
Qed.

Theorem seed_return_four_mul d k x :
  returns d x (2*(2*k)) <-> Nat.divide d (fib (2*k)*seed_weight x).
Proof.
  destruct x as [a b]. set (m:=2*k). set (v:=fib m). set (u:=fib (S m)-v).
  assert (add : fib (S m)=u+v) by (unfold u,v; pose proof (half_fib_le m); lia).
  assert (cass : u*(u+v)=v*v+1).
  { pose proof (proj1 (cassini_even_odd k)) as h.
    change (fib (S m)^2=v*fib (S (S m))+1) in h.
    rewrite (fib_step m),add in h. fold v in h. clear -h. clearbody u v. cbn [Nat.pow] in h. nia. }
  rewrite <- return_advance_iff, <- content_lucas_action, <- (seed_content_orbit (seed_action (2,1) (a,b)) m).
  apply seed_shift_return. rewrite (orbit_commutes next next (fun _ => eq_refl)).
  replace (2*m) with (m+m) by lia. rewrite orbit_add,!half_seed_state. apply seed_double_even_identity,cass.
Qed.

Theorem seed_weight_divides a b : Nat.divide (seed_weight (a,b)) (5*Nat.gcd a b).
Proof.
  unfold seed_weight; cbn [fst snd]. rewrite <- Nat.gcd_mul_mono_l. apply Nat.gcd_greatest.
  - replace (5*a) with (5*(a+3*b)-3*(5*b)) by lia.
    apply Nat.divide_sub_r; apply Nat.divide_mul_r; [apply Nat.gcd_divide_l|apply Nat.gcd_divide_r].
  - apply Nat.gcd_divide_r.
Qed.

Theorem seed_weight_five_iff a b : Nat.divide 5 (seed_weight (a,b)) <-> a mod 5=(2*b) mod 5.
Proof.
  unfold seed_weight; cbn [fst snd].
  pose proof (Nat.Div0.div_mod a 5). pose proof (Nat.Div0.div_mod (2*b) 5).
  pose proof (Nat.Div0.div_mod (a+3*b) 5).
  pose proof (Nat.mod_upper_bound a 5 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (2*b) 5 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (a+3*b) 5 ltac:(lia)). split.
  - intro h. pose proof (Nat.divide_trans _ _ _ h (Nat.gcd_divide_l _ _)) as l.
    apply Nat.Lcm0.mod_divide in l. lia.
  - intro eq. apply Nat.gcd_greatest; [apply Nat.Lcm0.mod_divide;lia|apply Nat.divide_factor_l].
Qed.

Theorem primitive_seed_weight a b (cop : Nat.gcd a b=1) :
  seed_weight (a,b) = if a mod 5 =? (2*b) mod 5 then 5 else 1.
Proof.
  pose proof (seed_weight_divides a b) as div. rewrite cop,Nat.mul_1_r in div.
  destruct (proj2 prime_factor_five _ div) as [one|five];
    destruct (Nat.eqb_spec (a mod 5) ((2*b) mod 5)) as [yes|no]; try assumption.
  - apply seed_weight_five_iff in yes. rewrite one in yes. destruct yes as [w eq]. lia.
  - exfalso. apply no,seed_weight_five_iff. rewrite five. apply Nat.divide_refl.
Qed.

Theorem seed_period_24_divisors d x (hd : 0<d) :
  exact_period d x 24 <-> Nat.divide d (144*seed_weight x) /\
    ~Nat.divide d (8*seed_weight x) /\ ~Nat.divide d (3*seed_weight x).
Proof.
  rewrite (period_24_seed_test d x hd).
  rewrite (seed_return_four_mul d 6 x),(seed_return_four_mul d 3 x),(seed_return_four_mul d 2 x).
  reflexivity.
Qed.

Theorem seed_period_24_largest a b (nz : a<>0 \/ b<>0) :
  exact_period (144*seed_weight (a,b)) (a,b) 24 /\
  forall d, 0<d -> exact_period d (a,b) 24 -> d<=144*seed_weight (a,b).
Proof.
  set (w:=seed_weight (a,b)). assert (wpos : 0<w).
  { destruct w eqn:eq; [|lia]. unfold w,seed_weight in eq; cbn [fst snd] in eq.
    pose proof (Nat.gcd_eq_0_l _ _ eq). lia. }
  split.
  - apply seed_period_24_divisors; [lia|]. fold w. split; [apply Nat.divide_refl|].
    split; intro h; apply Nat.divide_pos_le in h; lia.
  - intros d pos p. apply seed_period_24_divisors in p; [|exact pos].
    destruct p as [h _]. apply Nat.divide_pos_le; [lia|exact h].
Qed.

Theorem primitive_even_returns d j a b (cop : Nat.gcd a b=1) :
  returns d (a,b) (2*j) <-> returns d (if a mod 5 =? (2*b) mod 5 then (2,1) else (0,1)) (2*j).
Proof.
  destruct (Nat.Even_or_Odd j) as [[k eq]|[k eq]]; subst j.
  - rewrite !seed_return_four_mul, (primitive_seed_weight _ _ cop).
    destruct (a mod 5 =? (2*b) mod 5); reflexivity.
  - replace (2*k+1) with (S (2*k)) by lia. rewrite !seed_return_four_plus_two.
    unfold seed_content at 1. cbn [fst snd]. rewrite cop. destruct (a mod 5 =? (2*b) mod 5); reflexivity.
Qed.

Theorem fourfold_period_from_even_returns d x y (hd : 0<d)
  (same : forall j, returns d x (2*j) <-> returns d y (2*j)) k :
  exact_period d x (4*k) <-> exact_period d y (4*k).
Proof.
  assert (transfer : forall u v, (forall j, returns d u (2*j) <-> returns d v (2*j)) ->
    exact_period d u (4*k) -> exact_period d v (4*k)).
  { intros u v agree old. destruct (bounded_exact_period d hd v) as (q & pos & _ & test).
    change (forall n, returns d v n <-> Nat.divide q n) in test.
    assert (div : Nat.divide q (4*k)).
    { apply test. replace (4*k) with (2*(2*k)) by lia. apply agree,old.
      replace (2*(2*k)) with (4*k) by lia. apply Nat.divide_refl. }
    assert (twice : Nat.divide (4*k) (2*q)).
    { apply old,agree,test,Nat.divide_factor_r. }
    destruct twice as [s eq]. assert (even : q=2*(k*s)) by nia.
    assert (full : Nat.divide (4*k) q).
    { apply old. pose proof (proj2 (test q) (Nat.divide_refl _)) as hit.
      rewrite even in hit |- *. now apply agree. }
    rewrite <- (Nat.divide_antisym _ _ div full). exact (conj pos test). }
  split; apply transfer; intro j; specialize (same j); tauto.
Qed.

Theorem primitive_fourfold_period d a b k (hd : 0<d) (cop : Nat.gcd a b=1) :
  exact_period d (a,b) (4*k) <-> exact_period d (if a mod 5 =? (2*b) mod 5 then (2,1) else (0,1)) (4*k).
Proof. apply fourfold_period_from_even_returns; [exact hd|intro j; now apply primitive_even_returns]. Qed.

Definition sampled_period d x s q :=
  0<q /\ forall j, returns d x (s*j) <-> Nat.divide q j.

Theorem orbit_stride {A : Type} (f : A -> A) x s j :
  orbit (fun y => orbit f y s) x j = orbit f x (s*j).
Proof.
  induction j as [|j ih]; [now rewrite Nat.mul_0_r|].
  cbn [orbit]. now rewrite ih,Nat.mul_succ_r,orbit_add.
Qed.

Theorem sampled_return_times d x p (per : exact_period d x p) s j :
  returns d x (s*j) <-> Nat.divide (p/Nat.gcd p s) j.
Proof. rewrite (proj2 per). now apply seed_scaled_divides,per. Qed.

Local Lemma reduced_modulus_positive p s (hp : 0<p) : 0<p/Nat.gcd p s.
Proof.
  pose proof (seed_factor _ _ (Nat.gcd_divide_l p s)) as eq.
  destruct (p/Nat.gcd p s); nia.
Qed.

Theorem sampled_period_formula d x p (per : exact_period d x p) s q :
  sampled_period d x s q <-> q=p/Nat.gcd p s.
Proof.
  split.
  - intros [_ test]. apply Nat.divide_antisym.
    + apply test,(sampled_return_times _ _ _ per),Nat.divide_refl.
    + apply (sampled_return_times _ _ _ per),test,Nat.divide_refl.
  - intros ->. split; [apply reduced_modulus_positive,per|intro j; now apply sampled_return_times].
Qed.

Theorem sampled_period_spectrum d x p (per : exact_period d x p) q :
  (exists s, 0<s /\ sampled_period d x s q) <-> Nat.divide q p.
Proof.
  split.
  - intros [s [_ hit]]. apply (sampled_period_formula _ _ _ per) in hit. rewrite hit.
    exists (Nat.gcd p s). apply seed_factor,Nat.gcd_divide_l.
  - intros [s eq]. assert (pos : 0<s) by (pose proof (proj1 per); nia).
    exists s. split; [exact pos|]. apply (sampled_period_formula _ _ _ per).
    assert (g : Nat.gcd p s=s).
    { apply Nat.divide_antisym; [apply Nat.gcd_divide_r|apply Nat.gcd_greatest; [exists q;nia|apply Nat.divide_refl]]. }
    rewrite g,eq,Nat.mul_comm,Nat.div_mul; lia.
Qed.

Definition reference_seed a b : pair :=
  if a mod 5 =? (2*b) mod 5 then (2,1) else (0,1).

Theorem primitive_reference_return d a b n (hd : 0<d) (cop : Nat.gcd a b=1) :
  returns d (reference_seed a b) n -> returns d (a,b) n.
Proof.
  destruct (Nat.eq_dec (n mod 2) 0) as [even|odd].
  - assert (idx : n=2*(n/2)) by (pose proof (Nat.Div0.div_mod n 2);lia).
    rewrite idx. apply (primitive_even_returns _ _ _ _ cop).
  - assert (off : ~Nat.divide 4 n) by (intros [u eq]; subst n; replace (u*4) with ((2*u)*2) in odd by ring; now rewrite Nat.Div0.mod_mul in odd).
    unfold reference_seed. destruct (a mod 5 =? (2*b) mod 5).
    + intro hit. apply (proj1 (fib_return_universal d n)),(lucas_return_off_four _ _ hd off),hit.
    + apply (fun hit => proj1 (fib_return_universal d n) hit (a,b)).
Qed.

Theorem primitive_period_bounds d a b p q (hd : 0<d) (cop : Nat.gcd a b=1)
  (per : exact_period d (a,b) p) (ref : exact_period d (reference_seed a b) q) :
  Nat.divide p q /\ Nat.divide q (2*p).
Proof.
  split.
  - apply per,(primitive_reference_return _ _ _ _ hd cop),ref,Nat.divide_refl.
  - apply ref,(primitive_even_returns _ _ _ _ cop),per,Nat.divide_factor_r.
Qed.

Theorem primitive_period_dichotomy d a b p q (hd : 0<d) (cop : Nat.gcd a b=1)
  (per : exact_period d (a,b) p) (ref : exact_period d (reference_seed a b) q) :
  p=q \/ (q=2*p /\ p mod 2=1).
Proof.
  destruct (primitive_period_bounds _ _ _ _ _ hd cop per ref) as [[t eq] back].
  assert (small : Nat.divide t 2).
  { apply (proj1 (Nat.mul_divide_cancel_r _ _ p ltac:(pose proof (proj1 per);lia))).
    now rewrite <- eq. }
  assert (opts : t=1 \/ t=2).
  { pose proof (Nat.divide_pos_le _ _ ltac:(exact (Nat.lt_0_succ 1)) small).
    destruct small as [v h]. nia. }
  destruct opts as [one|two]; [left;nia|].
  right. split; [nia|]. destruct (Nat.eq_dec (p mod 2) 0) as [even|odd].
  - assert (idx : p=2*(p/2)) by (pose proof (Nat.Div0.div_mod p 2);lia).
    pose proof (proj2 (proj2 per p) (Nat.divide_refl _)) as hit.
    assert (refhit : returns d (reference_seed a b) p).
    { rewrite idx in hit |- *. now apply (primitive_even_returns _ _ _ _ cop). }
    apply ref in refhit. apply Nat.divide_pos_le in refhit; pose proof (proj1 per); nia.
  - pose proof (Nat.mod_upper_bound p 2 ltac:(lia));lia.
Qed.

Definition midpoint_period d x q :=
  if ((q mod 4 =? 2) && returnsb d x (q/2))%bool then q/2 else q.

Theorem primitive_midpoint_period d a b q (hd : 0<d) (cop : Nat.gcd a b=1)
  (ref : exact_period d (reference_seed a b) q) :
  exact_period d (a,b) (midpoint_period d (a,b) q).
Proof.
  destruct (bounded_exact_period d hd (a,b)) as (p & hp & _ & test).
  assert (per : exact_period d (a,b) p) by now split.
  destruct (primitive_period_dichotomy _ _ _ _ _ hd cop per ref) as [same|[dbl odd]].
  - subst q. unfold midpoint_period. destruct ((p mod 4 =? 2) && returnsb d (a,b) (p/2))%bool eqn:e; [|exact per].
    apply Bool.andb_true_iff in e as [two hit]. apply Nat.eqb_eq in two. apply returnsb_spec,per in hit.
    apply Nat.divide_pos_le in hit; pose proof (Nat.Div0.div_mod p 4); pose proof (Nat.Div0.div_mod p 2);
      pose proof (Nat.mod_upper_bound p 2 ltac:(lia)); lia.
  - assert (half : q/2=p) by (rewrite dbl,Nat.mul_comm,Nat.div_mul;lia).
    assert (two : q mod 4=2) by (pose proof (Nat.Div0.div_mod p 2);pose proof (Nat.Div0.div_mod q 4);
      pose proof (Nat.mod_upper_bound q 4 ltac:(lia));lia).
    assert (hit : returnsb d (a,b) p=true) by (apply returnsb_spec,per,Nat.divide_refl).
    unfold midpoint_period. now rewrite two,half,hit.
Qed.

Theorem normalized_midpoint_period d a b q (hd : 0<d) (nz : a<>0 \/ b<>0)
  (ref : exact_period (d/Nat.gcd d (Nat.gcd a b)) (reference_seed (a/Nat.gcd a b) (b/Nat.gcd a b)) q) :
  exact_period d (a,b) (midpoint_period d (a,b) q).
Proof.
  set (g:=Nat.gcd a b) in *. set (m:=d/Nat.gcd d g) in *.
  assert (pos : 0<m) by now apply reduced_modulus_positive.
  assert (cop : Nat.gcd (a/g) (b/g)=1).
  { apply Nat.gcd_div_gcd; [|reflexivity]. intro zero. unfold g in zero.
    pose proof (Nat.gcd_eq_0_l _ _ zero). pose proof (Nat.gcd_eq_0_r _ _ zero). tauto. }
  pose proof (primitive_midpoint_period _ _ _ _ pos cop ref) as found.
  apply (exact_period_primitive_seed _ _ _ _ hd). fold g m.
  assert (same : returns d (a,b) (q/2) <-> returns m (a/g,b/g) (q/2)).
  { pose proof (return_scaled_seed d g (a/g,b/g) (q/2) hd) as h.
    unfold scale_pair in h; cbn [fst snd] in h.
    rewrite <- (seed_factor g a (Nat.gcd_divide_l _ _)), <- (seed_factor g b (Nat.gcd_divide_r _ _)) in h. exact h. }
  assert (eq : returnsb d (a,b) (q/2)=returnsb m (a/g,b/g) (q/2)).
  { apply Bool.eq_true_iff_eq. now rewrite !returnsb_spec. }
  unfold midpoint_period in *. now rewrite eq.
Qed.

Theorem reference_period_off_four d q (hd : 0<d) (off : ~Nat.divide 4 q) a b :
  exact_period d (reference_seed a b) q <-> exact_period d (0,1) q.
Proof. unfold reference_seed. destruct (a mod 5 =? (2*b) mod 5); [now apply lucas_period_off_four|reflexivity]. Qed.

Theorem primitive_period_candidates d a b p f l (hd : 0<d) (cop : Nat.gcd a b=1)
  (per : exact_period d (a,b) p) (fibp : exact_period d (0,1) f) (luc : exact_period d (2,1) l) :
  p=f \/ p=l \/ (f=2*p /\ p mod 2=1).
Proof.
  destruct (bounded_exact_period d hd (reference_seed a b)) as (q & pos & _ & hits).
  assert (ref : exact_period d (reference_seed a b) q) by now split.
  destruct (primitive_period_dichotomy _ _ _ _ _ hd cop per ref) as [same|[dbl odd]].
  - subst q. unfold reference_seed in ref. destruct (a mod 5 =? (2*b) mod 5).
    + right;left. eapply exact_period_unique; eassumption.
    + left. eapply exact_period_unique; eassumption.
  - assert (off : ~Nat.divide 4 q) by (intros [t eq]; pose proof (Nat.Div0.div_mod p 2);lia).
    apply (reference_period_off_four _ _ hd off _ _) in ref.
    rewrite (exact_period_unique _ _ _ _ fibp ref). tauto.
Qed.

Theorem primitive_odd_period_test d a b r (hd : 0<d) (cop : Nat.gcd a b=1) (odd : r mod 2=1) :
  exact_period d (a,b) r <-> returns d (a,b) r /\
    (exact_period d (0,1) r \/ exact_period d (0,1) (2*r)).
Proof.
  pose proof (Nat.Div0.div_mod r 2) as parity.
  assert (one : ~Nat.divide 4 r) by (intros [t eq];lia).
  assert (two : ~Nat.divide 4 (2*r)) by (intros [t eq];lia).
  split.
  - intro per. split; [apply per,Nat.divide_refl|].
    destruct (bounded_exact_period d hd (reference_seed a b)) as (q & pos & _ & hits).
    assert (ref : exact_period d (reference_seed a b) q) by now split.
    destruct (primitive_period_dichotomy _ _ _ _ _ hd cop per ref) as [same|[dbl _]]; subst q.
    + left. now apply (reference_period_off_four _ _ hd one a b).
    + right. now apply (reference_period_off_four _ _ hd two a b).
  - intros [hit [fibp|fibp]].
    + apply (reference_period_off_four _ _ hd one a b) in fibp.
      pose proof (primitive_midpoint_period _ _ _ _ hd cop fibp) as per.
      assert (ne : r mod 4<>2) by (pose proof (Nat.Div0.div_mod r 4);lia).
      apply Nat.eqb_neq in ne. unfold midpoint_period in per. now rewrite ne in per.
    + apply (reference_period_off_four _ _ hd two a b) in fibp.
      pose proof (primitive_midpoint_period _ _ _ _ hd cop fibp) as per.
      assert (rem : (2*r) mod 4=2) by (pose proof (Nat.Div0.div_mod (2*r) 4);
        pose proof (Nat.mod_upper_bound (2*r) 4 ltac:(lia));lia).
      apply returnsb_spec in hit. unfold midpoint_period in per.
      replace (2*r/2) with r in per by (rewrite Nat.mul_comm,Nat.div_mul;lia).
      now rewrite rem,hit in per.
Qed.

Theorem midpoint_eleven_family s (pos : 0<s) :
  exact_period (11*s) (s,4*s) 5 /\ exact_period (11*s) (s,8*s) 10.
Proof.
  assert (g : Nat.gcd (11*s) s=s).
  { apply Nat.divide_antisym; [apply Nat.gcd_divide_r|].
    apply Nat.gcd_greatest; [apply Nat.divide_factor_r|apply Nat.divide_refl]. }
  assert (reduce : forall b q, exact_period (11*s) (s,b*s) q <-> exact_period 11 (1,b) q).
  { intros b q. pose proof (exact_period_scaled_seed (11*s) s (1,b) q ltac:(lia)) as e.
    unfold scale_pair in e. cbn [fst snd] in e. rewrite Nat.mul_1_r,g,Nat.div_mul in e by lia.
    now rewrite (Nat.mul_comm s b) in e. }
  destruct mod_eleven_seed_periods as [five [ten _]].
  split; apply reduce; assumption.
Qed.

Definition odd_primitive_factor n := fst (orbit next (2,1) n)/return_gcd n.

Theorem seed_return_displacements d n a b :
  returns d (a,b) n <->
  Nat.divide d (a*fib n+b*(fib (S n)-1)) /\ Nat.divide d (b*fib n+(a+b)*(fib (S n)-1)).
Proof.
  set (f:=fib n). set (c:=fib (S n)-1).
  assert (succ : fib (S n)=c+1) by (unfold c; pose proof (delay_fib_pos n);lia).
  assert (move : seed_action (a,b) (0,1)=next (a,b)) by (unfold seed_action,next;cbn [fst snd]; f_equal;ring).
  assert (state : orbit next (next (a,b)) n=seed_sum (next (a,b)) (scale_pair 1 (seed_action (a,b) (f,c)))).
  { rewrite <- move at 1. rewrite seed_superposition,fib_pair,succ.
    unfold next,seed_action,seed_sum,scale_pair; cbn [fst snd]; fold f. f_equal; ring. }
  rewrite <- return_advance_iff, (seed_shift_return d n _ _ _ state).
  unfold seed_content,seed_action; cbn [fst snd]. rewrite Nat.mul_1_l.
  split; [intro h; split; eapply Nat.divide_trans; [exact h|apply Nat.gcd_divide_l|exact h|apply Nat.gcd_divide_r]|
    intros [l r]; now apply Nat.gcd_greatest].
Qed.

Theorem odd_displacement_determinant k :
  let n:=S (2*k) in let f:=fib n in let c:=fib (S n)-1 in
  f*(f+c)=c*c+fst (orbit next (2,1) n).
Proof.
  cbv zeta. set (n:=S (2*k)). set (f:=fib n). set (c:=fib (S n)-1).
  pose proof (proj2 (cassini_even_odd k)) as cass.
  change (f*fib (S (S n))=fib (S n)^2+1) in cass. rewrite (fib_step n) in cass. fold f in cass.
  assert (gap : fib (S n)=c+1) by (unfold c;pose proof (delay_fib_pos n);lia).
  rewrite lucas_half_trace. fold f. assert (le : f<=fib (S n)) by apply half_fib_le.
  rewrite gap in cass,le |- *. cbn [Nat.pow] in cass. clearbody c f. nia.
Qed.

Local Lemma primitive_matrix_upper a b g u v h d (cop : Nat.gcd a b=1) (det : u*(u+v)=v*v+h)
  (l : Nat.divide d (g*(u*a+v*b))) (r : Nat.divide d (g*(v*a+(u+v)*b))) : Nat.divide d (g*h).
Proof.
  assert (da : Nat.divide d (g*h*a)).
  { replace (g*h*a) with ((u+v)*(g*(u*a+v*b))-v*(g*(v*a+(u+v)*b))).
    - apply Nat.divide_sub_r; now apply Nat.divide_mul_r.
    - pose proof (f_equal (Nat.mul (g*a)) det); nia. }
  assert (db : Nat.divide d (g*h*b)).
  { replace (g*h*b) with (u*(g*(v*a+(u+v)*b))-v*(g*(u*a+v*b))).
    - apply Nat.divide_sub_r; now apply Nat.divide_mul_r.
    - pose proof (f_equal (Nat.mul (g*b)) det); nia. }
  pose proof (Nat.gcd_greatest _ _ _ da db) as both. now rewrite Nat.gcd_mul_mono_l,cop,Nat.mul_1_r in both.
Qed.

Local Lemma primitive_matrix_witness g u v h (gp : 0<g) (hp : 0<h)
  (cop : Nat.gcd u v=1) (det : u*(u+v)=v*v+h) :
  exists a b, Nat.gcd a b=1 /\ Nat.divide (g*h) (g*(u*a+v*b)) /\ Nat.divide (g*h) (g*(v*a+(u+v)*b)).
Proof.
  set (a:=u+v). set (b:=g*h*a-v).
  assert (le : v<=g*h*a) by (unfold a; assert (0<g*h) by nia; nia).
  assert (sum : b+v=g*h*a) by (unfold b; lia).
  assert (unit : Nat.gcd a v=1) by (unfold a;rewrite Nat.gcd_comm,Nat.gcd_add_diag_r,Nat.gcd_comm;exact cop).
  assert (ab : Nat.gcd a b=1).
  { assert (dv : Nat.divide (Nat.gcd a b) v).
    { replace v with (g*h*a-b) by lia. apply Nat.divide_sub_r; [apply Nat.divide_mul_r,Nat.gcd_divide_l|apply Nat.gcd_divide_r]. }
    apply Nat.divide_1_r. rewrite <- unit. apply Nat.gcd_greatest; [apply Nat.gcd_divide_l|exact dv]. }
  exists a,b. split; [exact ab|]. split.
  - exists (1+v*g*a). fold a in det. pose proof (f_equal (Nat.mul g) det).
    pose proof (f_equal (Nat.mul (g*v)) sum). clearbody b a. nia.
  - exists (g*a*a). fold a. pose proof (f_equal (Nat.mul (g*a)) sum). clearbody b a. nia.
Qed.

Local Lemma odd_matrix_data k :
  let n:=S (2*k) in let g:=return_gcd n in
  exists u v h, 0<g /\ 0<h /\ Nat.gcd u v=1 /\ fib n=g*u /\ fib (S n)-1=g*v /\
    u*(u+v)=v*v+h /\ fst (orbit next (2,1) n)=g*(g*h) /\ odd_primitive_factor n=g*h.
Proof.
  cbv zeta. set (n:=S (2*k)). set (g:=return_gcd n). set (f:=fib n). set (c:=fib (S n)-1).
  set (u:=f/g). set (v:=c/g). set (l:=fst (orbit next (2,1) n)).
  assert (gp : 0<g) by (apply return_gcd_positive;unfold n;lia).
  assert (fu : f=g*u) by (apply seed_factor,Nat.gcd_divide_l).
  assert (cv : c=g*v) by (apply seed_factor,Nat.gcd_divide_r).
  assert (unit : Nat.gcd u v=1) by (apply Nat.gcd_div_gcd; [lia|reflexivity]).
  assert (lp : 0<l) by (unfold l;rewrite lucas_half_trace;pose proof (delay_fib_pos n);pose proof (half_fib_le n);lia).
  pose proof (odd_displacement_determinant k) as det. change (f*(f+c)=c*c+l) in det.
  rewrite fu,cv in det. assert (bal : (g*g)*(u*(u+v))=(g*g)*(v*v)+l) by (clearbody u v g l;nia).
  assert (lt : v*v<u*(u+v)).
  { destruct (le_dec (u*(u+v)) (v*v)) as [bad|good];[pose proof (Nat.mul_le_mono_l _ _ (g*g) bad);lia|lia]. }
  set (h:=u*(u+v)-v*v). assert (eh : u*(u+v)=v*v+h) by (unfold h;lia).
  rewrite eh,Nat.mul_add_distr_l in bal. assert (lh : l=g*(g*h)) by nia.
  exists u,v,h. repeat split; try assumption; [unfold h;lia|].
  change (l/g=g*h). rewrite lh,Nat.mul_comm,Nat.div_mul;lia.
Qed.

Theorem odd_primitive_return_moduli d k :
  (exists a b, Nat.gcd a b=1 /\ returns d (a,b) (S (2*k))) <-> Nat.divide d (odd_primitive_factor (S (2*k))).
Proof.
  set (n:=S (2*k)). set (g:=return_gcd n).
  destruct (odd_matrix_data k) as (u & v & h & gp & hp & unit & fu & cv & det & _ & val).
  fold n in gp,fu,cv,val. fold g in gp,fu,cv,val. assert (test : forall a b, returns d (a,b) n <->
    Nat.divide d (g*(u*a+v*b)) /\ Nat.divide d (g*(v*a+(u+v)*b))).
  { intros a b. rewrite seed_return_displacements,fu,cv.
    replace (a*(g*u)+b*(g*v)) with (g*(u*a+v*b)) by ring.
    replace (b*(g*u)+(a+b)*(g*v)) with (g*(v*a+(u+v)*b)) by ring. reflexivity. }
  rewrite val. split.
  - intros (a & b & cop & ret). apply test in ret as [l r]. now apply (primitive_matrix_upper a b g u v h d).
  - intro div. destruct (primitive_matrix_witness _ _ _ _ gp hp unit det) as (a & b & cop & l & r).
    exists a,b. split; [exact cop|apply test;split; eapply Nat.divide_trans; eassumption].
Qed.

Theorem odd_primitive_factor_product k :
  return_gcd (S (2*k))*odd_primitive_factor (S (2*k))=fst (orbit next (2,1) (S (2*k))).
Proof. destruct (odd_matrix_data k) as (u & v & h & _ & _ & _ & _ & _ & _ & eq & val). now rewrite val,eq. Qed.

Theorem odd_primitive_factor_closed k : odd_primitive_factor (S (2*k))=
  if S (2*k) mod 3 =? 0 then fst (orbit next (2,1) (S (2*k)))/2 else fst (orbit next (2,1) (S (2*k))).
Proof. unfold odd_primitive_factor. rewrite odd_return_gcd. destruct (S (2*k) mod 3 =? 0); [reflexivity|apply Nat.div_1_r]. Qed.

Theorem odd_primitive_exact_moduli d k (hd : 0<d) :
  (exists a b, Nat.gcd a b=1 /\ exact_period d (a,b) (S (2*k))) <->
  Nat.divide d (odd_primitive_factor (S (2*k))) /\
    (exact_period d (0,1) (S (2*k)) \/ exact_period d (0,1) (2*S (2*k))).
Proof.
  assert (odd : S (2*k) mod 2=1) by (pose proof (Nat.Div0.div_mod (S (2*k)) 2);
    pose proof (Nat.mod_upper_bound (S (2*k)) 2 ltac:(lia));lia).
  rewrite <- odd_primitive_return_moduli. split.
  - intros (a & b & cop & per). apply (primitive_odd_period_test _ _ _ _ hd cop odd) in per as [hit p].
    split; [now exists a,b|exact p].
  - intros [(a & b & cop & hit) p]. exists a,b. split; [exact cop|].
    apply (primitive_odd_period_test _ _ _ _ hd cop odd);tauto.
Qed.

Local Lemma odd_lucas_growth k :
  2*fst (orbit next (2,1) (S (2*k))) < fst (orbit next (2,1) (S (2*S k))).
Proof.
  assert (grow : forall n, 0<fst (orbit next (2,1) (S n)) /\
    fst (orbit next (2,1) (S n))<snd (orbit next (2,1) (S n))).
  { induction n as [|n ih]; [split; simpl; lia|]. change (0<snd (orbit next (2,1) (S n)) /\
    snd (orbit next (2,1) (S n))<fst (orbit next (2,1) (S n))+snd (orbit next (2,1) (S n))). lia. }
  specialize (grow (2*k)). replace (S (2*S k)) with (S (S (S (2*k)))) by lia.
  change (2*fst (orbit next (2,1) (S (2*k)))<fst (orbit next (2,1) (S (2*k)))+snd (orbit next (2,1) (S (2*k)))). lia.
Qed.

Theorem odd_primitive_factor_increasing i j (lt : i<j) :
  odd_primitive_factor (S (2*i))<odd_primitive_factor (S (2*j)).
Proof.
  assert (step : forall k, odd_primitive_factor (S (2*k))<odd_primitive_factor (S (2*S k))).
  { intro k. pose proof (odd_primitive_factor_product k) as low. pose proof (odd_primitive_factor_product (S k)) as high.
    pose proof (odd_lucas_growth k). rewrite odd_return_gcd in low,high.
    destruct (S (2*k) mod 3 =? 0), (S (2*S k) mod 3 =? 0);lia. }
  induction j as [|j ih]; [lia|]. destruct (Nat.eq_dec i j) as [->|ne]; [apply step|].
  eapply Nat.lt_trans; [apply ih;lia|apply step].
Qed.

Theorem odd_maximum_exact_period k :
  let d:=odd_primitive_factor (S (2*k)) in
  0<d /\ exists a b, Nat.gcd a b=1 /\ exact_period d (a,b) (S (2*k)).
Proof.
  cbv zeta. set (d:=odd_primitive_factor (S (2*k))).
  assert (positive : forall j, 0<odd_primitive_factor (S (2*j))).
  { intro j. destruct (odd_matrix_data j) as (u & v & h & gp & hp & _ & _ & _ & _ & _ & eq). rewrite eq;nia. }
  assert (pos : 0<d) by apply positive. split; [exact pos|].
  destruct (proj2 (odd_primitive_return_moduli d k) (Nat.divide_refl d)) as (a & b & cop & hit).
  destruct (bounded_exact_period d pos (a,b)) as (p & pp & _ & test).
  change (forall n, returns d (a,b) n <-> Nat.divide p n) in test.
  apply test in hit as div. pose proof (Nat.divide_pos_le _ _ ltac:(exact (Nat.lt_0_succ (2*k))) div).
  assert (odd : p mod 2=1).
  { pose proof (Nat.Div0.div_mod p 2). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)).
    destruct (Nat.eq_dec (p mod 2) 0) as [even|ne]; [|lia].
    assert (two : Nat.divide 2 p) by now apply Nat.Lcm0.mod_divide.
    destruct (Nat.divide_trans _ _ _ two div) as [w eq]. lia. }
  assert (idx : p=S (2*(p/2))) by (pose proof (Nat.Div0.div_mod p 2);lia).
  pose proof (proj2 (test p) (Nat.divide_refl _)) as self. rewrite idx in self.
  assert (fac : Nat.divide d (odd_primitive_factor (S (2*(p/2))))) by
    (apply odd_primitive_return_moduli;now exists a,b).
  pose proof (Nat.divide_pos_le _ _ (positive (p/2)) fac) as bound.
  assert (eq : p=S (2*k)).
  { destruct (Nat.eq_dec p (S (2*k))); [assumption|].
    pose proof (odd_primitive_factor_increasing (p/2) k ltac:(lia)). unfold d in bound;lia. }
  exists a,b. split; [exact cop|rewrite <- eq; exact (conj pp test)].
Qed.

Theorem no_seed_period_two d a b : ~exact_period d (a,b) 2.
Proof.
  intro per. pose proof (proj2 (proj2 per 2) (Nat.divide_refl _)) as hit.
  apply (seed_return_four_plus_two d 0 (a,b)) in hit. change (Nat.divide d (1*Nat.gcd a b)) in hit.
  rewrite Nat.mul_1_l in hit. assert (fixed : exact_period d (a,b) 1).
  { apply seed_period_one_iff. split; eapply Nat.divide_trans; [exact hit|apply Nat.gcd_divide_l|exact hit|apply Nat.gcd_divide_r]. }
  discriminate (exact_period_unique _ _ _ _ per fixed).
Qed.

Theorem primitive_period_spectrum p :
  (exists d a b, 0<d /\ Nat.gcd a b=1 /\ exact_period d (a,b) p) <-> p=1 \/ 3<=p.
Proof.
  split.
  - intros (d & a & b & _ & _ & per). pose proof (proj1 per).
    assert (p<>2) by (intros ->; exact (no_seed_period_two _ _ _ per)). lia.
  - intro allowed. destruct (Nat.eq_dec (p mod 2) 0) as [even|odd].
    + assert (div : Nat.divide 2 p) by now apply Nat.Lcm0.mod_divide.
      destruct (proj2 (lucas_period_spectrum p) ltac:(pose proof (Nat.Div0.div_mod p 2);intuition lia)) as (d & hd & per).
      exists d,2,1. split; [exact hd|now split].
    + assert (idx : S (2*(p/2))=p) by (pose proof (Nat.Div0.div_mod p 2);pose proof (Nat.mod_upper_bound p 2 ltac:(lia));lia).
      destruct (odd_maximum_exact_period (p/2)) as [hd (a & b & cop & per)]. rewrite idx in hd,per. now exists (odd_primitive_factor p),a,b.
Qed.

Theorem all_seed_period_spectrum p :
  (exists d a b, 0<d /\ exact_period d (a,b) p) <-> p=1 \/ 3<=p.
Proof.
  split.
  - intros (d & a & b & _ & per). pose proof (proj1 per).
    assert (p<>2) by (intros ->;exact (no_seed_period_two _ _ _ per)). lia.
  - intro h. destruct (proj2 (primitive_period_spectrum p) h) as (d & a & b & hd & _ & per).
    now exists d,a,b.
Qed.

Theorem primitive_period_nine_moduli d (hd : 0<d) :
  (exists a b, Nat.gcd a b=1 /\ exact_period d (a,b) 9) <-> d=19 \/ d=38.
Proof.
  rewrite (odd_primitive_exact_moduli d 4 hd).
  change (Nat.divide d 38 /\ (exact_period d (0,1) 9 \/ exact_period d (0,1) 18) <-> d=19 \/ d=38).
  assert (one : exact_period 1 (0,1) 1) by (apply seed_period_one_iff; split;apply Nat.divide_1_l).
  assert (p19 : exact_period 19 (0,1) 18) by (apply exact_period_certificate;split; [lia|split;reflexivity]).
  assert (p38 : exact_period 38 (0,1) 18).
  { exact (exact_period_lcm _ _ _ _ _ pisano_two p19). }
  split.
  - intros [div p]. pose proof (Nat.divide_pos_le _ _ ltac:(exact (Nat.lt_0_succ 37)) div) as bound.
    set (keep:=fun i => (38 mod i =? 0)).
    assert (table : filter keep (seq 1 38)=1::2::19::38::nil) by reflexivity.
    assert (member : In d (filter keep (seq 1 38))).
    { apply filter_In. split; [apply in_seq;lia|unfold keep;apply Nat.eqb_eq,Nat.Lcm0.mod_divide,div]. }
    rewrite table in member. cbn in member. destruct member as [e|[e|[e|[e|no]]]]; try tauto;try lia;subst d.
    + destruct p as [h|h];pose proof (exact_period_unique _ _ _ _ one h);lia.
    + destruct p as [h|h];pose proof (exact_period_unique _ _ _ _ pisano_two h);lia.
  - intros [eq|eq]; subst d; split; try (apply Nat.Lcm0.mod_divide;reflexivity); tauto.
Qed.

Theorem period_nine_witnesses : exact_period 19 (1,5) 9 /\ exact_period 38 (1,24) 9.
Proof. split; apply exact_period_certificate; split; [lia|split;reflexivity|lia|split;reflexivity]. Qed.

(* Count one representative of each residue class using 1 through d. *)
Fixpoint residue_sum (d : nat) (f : nat -> nat) : nat :=
  match d with 0 => 0 | S k => residue_sum k f + f (S k) end.
Definition grid_sum d (f : nat -> nat -> nat) :=
  residue_sum d (fun b => residue_sum d (fun a => f a b)).
Definition return_population d n :=
  grid_sum d (fun a b => if returnsb d (a,b) n then 1 else 0).

Local Lemma residue_sum_ext n f h : (forall i, f i=h i) -> residue_sum n f=residue_sum n h.
Proof. intro eq. induction n; cbn; [reflexivity|now rewrite IHn,eq]. Qed.

Local Lemma residue_sum_scale n c f :
  residue_sum n (fun i => c*f i)=c*residue_sum n f.
Proof. induction n; cbn; [lia|rewrite IHn; nia]. Qed.

Local Lemma residue_sum_zero n : residue_sum n (fun _ => 0)=0.
Proof. induction n; cbn; lia. Qed.

Definition multipleb d z := z mod d =? 0.
Local Lemma multipleb_spec d z : multipleb d z=true <-> Nat.divide d z.
Proof. unfold multipleb. rewrite Nat.eqb_eq. apply Nat.Lcm0.mod_divide. Qed.

Local Lemma quotient_increment x q (pos : 0<q) :
  S x/q = x/q + (if multipleb q (S x) then 1 else 0).
Proof.
  pose proof (Nat.div_mod x q ltac:(lia)) as decomp.
  pose proof (Nat.mod_upper_bound x q ltac:(lia)) as bound.
  destruct (Nat.eq_dec (S (x mod q)) q) as [wrap|inside].
  - assert (eq : S x = q*S (x/q)+0) by nia.
    pose proof (Nat.div_unique _ _ _ _ pos eq) as quo.
    pose proof (Nat.mod_unique _ _ _ _ pos eq) as rem.
    unfold multipleb. rewrite <-rem. cbn [Nat.eqb]. lia.
  - assert (lt : S (x mod q)<q) by lia.
    assert (eq : S x=q*(x/q)+S (x mod q)) by nia.
    pose proof (Nat.div_unique _ _ _ _ lt eq) as quo.
    pose proof (Nat.mod_unique _ _ _ _ lt eq) as rem.
    unfold multipleb. rewrite <-rem. cbn [Nat.eqb]. lia.
Qed.

Local Lemma quotient_telescope n q t (pos : 0<q) :
  residue_sum n (fun a => if multipleb q (t+a) then 1 else 0)+t/q=(t+n)/q.
Proof.
  induction n as [|n ih]; [cbn; now rewrite Nat.add_0_r|].
  cbn [residue_sum]. rewrite Nat.add_succ_r, quotient_increment by assumption. lia.
Qed.

Theorem shifted_multiple_count d s t (hd : 0<d) :
  residue_sum d (fun a => if multipleb d (s*(t+a)) then 1 else 0)=Nat.gcd d s.
Proof.
  set (g:=Nat.gcd d s). set (q:=d/g).
  assert (prod : d=g*q) by (apply seed_factor,Nat.gcd_divide_l).
  assert (pos : 0<q) by nia.
  assert (row : forall a, multipleb d (s*(t+a))=multipleb q (t+a)).
  { intro a. apply Bool.eq_true_iff_eq. rewrite !multipleb_spec. apply seed_scaled_divides,hd. }
  transitivity (residue_sum d (fun a => if multipleb q (t+a) then 1 else 0)).
  - apply residue_sum_ext. intro a. now rewrite row.
  - pose proof (quotient_telescope d q t pos) as total.
    assert (shift : (t+d)/q=t/q+g).
    { rewrite prod at 1. apply Nat.div_add. lia. }
    rewrite shift in total. lia.
Qed.

Theorem shifted_grid_population d s u (shift : nat -> nat) (hd : 0<d) :
  grid_sum d (fun a b => if (multipleb d (s*(shift b+a)) && multipleb d (u*b))%bool then 1 else 0) =
  Nat.gcd d s * Nat.gcd d u.
Proof.
  unfold grid_sum. transitivity (residue_sum d (fun b => Nat.gcd d s * (if multipleb d (u*b) then 1 else 0))).
  - apply residue_sum_ext. intro b. destruct (multipleb d (u*b)) eqn:h.
    + rewrite Nat.mul_1_r, <- (shifted_multiple_count d s (shift b) hd). apply residue_sum_ext.
      intro a. now rewrite Bool.andb_true_r.
    + rewrite Nat.mul_0_r. transitivity (residue_sum d (fun _ => 0)); [|apply residue_sum_zero].
      apply residue_sum_ext. intro a. now rewrite Bool.andb_false_r.
  - rewrite residue_sum_scale. f_equal. apply (shifted_multiple_count d u 0 hd).
Qed.

Local Lemma grid_sum_ext d f h : (forall a b, f a b=h a b) -> grid_sum d f=grid_sum d h.
Proof. intro eq. apply residue_sum_ext. intro b. apply residue_sum_ext. intro a. apply eq. Qed.

Local Lemma gcd_multiple_test d s a b :
  Nat.divide d (s*Nat.gcd a b) <-> Nat.divide d (s*a) /\ Nat.divide d (s*b).
Proof.
  rewrite <-Nat.gcd_mul_mono_l. split.
  - intro h. split; eapply Nat.divide_trans; [exact h|apply Nat.gcd_divide_l|exact h|apply Nat.gcd_divide_r].
  - intros [x y]. now apply Nat.gcd_greatest.
Qed.

Theorem return_population_four_plus_two d k (hd : 0<d) :
  return_population d (2*S (2*k))=Nat.gcd d (fst (orbit next (2,1) (S (2*k))))^2.
Proof.
  set (s:=fst (orbit next (2,1) (S (2*k)))).
  rewrite Nat.pow_2_r.
  rewrite <- (shifted_grid_population d s s (fun _ => 0) hd).
  apply grid_sum_ext. intros a b. assert (test : returnsb d (a,b) (2*S (2*k)) =
    (multipleb d (s*a) && multipleb d (s*b))%bool).
  { apply Bool.eq_true_iff_eq. rewrite returnsb_spec,Bool.andb_true_iff,!multipleb_spec,seed_return_four_plus_two.
    apply gcd_multiple_test. }
  now rewrite test.
Qed.

Theorem return_population_four_mul d k (hd : 0<d) :
  return_population d (2*(2*k))=Nat.gcd d (fib (2*k))*Nat.gcd d (5*fib (2*k)).
Proof.
  set (s:=fib (2*k)). rewrite <- (shifted_grid_population d s (5*s) (fun b => 3*b) hd).
  apply grid_sum_ext. intros a b. assert (test : returnsb d (a,b) (2*(2*k)) =
    (multipleb d (s*(3*b+a)) && multipleb d ((5*s)*b))%bool).
  { apply Bool.eq_true_iff_eq. rewrite returnsb_spec,Bool.andb_true_iff,!multipleb_spec,seed_return_four_mul.
    unfold seed_weight; cbn [fst snd]. rewrite gcd_multiple_test. fold s.
    replace (3*b+a) with (a+3*b) by lia. now replace (5*s*b) with (s*(5*b)) by ring. }
  now rewrite test.
Qed.

Theorem return_population_twenty_four d (hd : 0<d) :
  return_population d 24=Nat.gcd d 144*Nat.gcd d 720.
Proof. exact (return_population_four_mul d 6 hd). Qed.

Definition first_returnb d x n :=
  ((0 <? n) && returnsb d x n && forallb (fun k => negb (returnsb d x k)) (seq 1 (n-1)))%bool.
Definition exact_population d n :=
  grid_sum d (fun a b => if first_returnb d (a,b) n then 1 else 0).

Local Lemma first_returnb_spec d x n : first_returnb d x n=true <-> exact_period d x n.
Proof. unfold first_returnb. rewrite !Bool.andb_true_iff,Nat.ltb_lt,returnsb_spec,exact_period_certificate. tauto. Qed.

Local Lemma residue_sum_add d f h : residue_sum d f+residue_sum d h=residue_sum d (fun i => f i+h i).
Proof. induction d; cbn; lia. Qed.

Local Lemma grid_add d f h : grid_sum d f+grid_sum d h=grid_sum d (fun a b => f a b+h a b).
Proof. unfold grid_sum. rewrite residue_sum_add. apply residue_sum_ext. intro b. apply residue_sum_add. Qed.

Theorem exact_population_twenty_four_balance d (hd : 0<d) :
  exact_population d 24+return_population d 12+return_population d 8=return_population d 24+return_population d 4.
Proof.
  unfold exact_population,return_population. rewrite !grid_add. apply grid_sum_ext. intros a b.
  set (x:=(a,b)). assert (inter : returnsb d x 4=(returnsb d x 12 && returnsb d x 8)%bool).
  { apply Bool.eq_true_iff_eq. rewrite Bool.andb_true_iff,!returnsb_spec. apply (seed_return_gcd d hd x 12 8). }
  assert (exact : first_returnb d x 24=(returnsb d x 24 && negb (returnsb d x 12) && negb (returnsb d x 8))%bool).
  { apply Bool.eq_true_iff_eq. rewrite first_returnb_spec,period_24_seed_test by assumption.
    rewrite !Bool.andb_true_iff,!Bool.negb_true_iff, <- !Bool.not_true_iff_false,!returnsb_spec. split.
    - intros [r [s t]]. exact (conj (conj r s) t).
    - intros [[r s] t]. exact (conj r (conj s t)). }
  assert (lift : returnsb d x 12=true -> returnsb d x 24=true).
  { rewrite !returnsb_spec. apply (return_multiple _ _ 12 2). }
  assert (lift8 : returnsb d x 8=true -> returnsb d x 24=true).
  { rewrite !returnsb_spec. apply (return_multiple _ _ 8 3). }
  rewrite inter,exact. destruct (returnsb d x 12), (returnsb d x 8), (returnsb d x 24); cbn; intuition discriminate.
Qed.

Theorem exact_population_twenty_four d (hd : 0<d) :
  exact_population d 24=Nat.gcd d 144*Nat.gcd d 720+Nat.gcd d 5-
    (Nat.gcd d 8*Nat.gcd d 40+Nat.gcd d 3*Nat.gcd d 15).
Proof.
  assert (four : return_population d 4=Nat.gcd d 1*Nat.gcd d 5) by exact (return_population_four_mul d 1 hd).
  assert (eight : return_population d 8=Nat.gcd d 3*Nat.gcd d 15) by exact (return_population_four_mul d 2 hd).
  assert (twelve : return_population d 12=Nat.gcd d 8*Nat.gcd d 40) by exact (return_population_four_mul d 3 hd).
  pose proof (exact_population_twenty_four_balance d hd) as eq.
  assert (unit : Nat.gcd d 1=1) by (rewrite Nat.gcd_comm; reflexivity).
  rewrite four,eight,twelve,return_population_twenty_four,unit,Nat.mul_1_l in eq by assumption. lia.
Qed.

Theorem population_mod_twenty_four : return_population 24 24=576 /\ exact_population 24 24=504.
Proof. rewrite return_population_twenty_four,exact_population_twenty_four by lia. vm_compute. auto. Qed.

Definition seed_return_factor a b n :=
  let f := fib n in let c := fib (S n)-1 in
  Nat.gcd (a*f+b*c) (b*f+(a+b)*c).

Theorem seed_return_factor_test d a b n :
  returns d (a,b) n <-> Nat.divide d (seed_return_factor a b n).
Proof.
  rewrite seed_return_displacements. unfold seed_return_factor. split.
  - intros [l r]. now apply Nat.gcd_greatest.
  - intro h. split; eapply Nat.divide_trans; [exact h|apply Nat.gcd_divide_l|exact h|apply Nat.gcd_divide_r].
Qed.

Theorem seed_return_factor_positive a b n (nz : a<>0 \/ b<>0) (pos : 0<n) :
  0<seed_return_factor a b n.
Proof.
  destruct n; [lia|]. pose proof (delay_fib_pos n) as fp.
  destruct (seed_return_factor a b (S n)) eqn:g; [|lia].
  unfold seed_return_factor in g. pose proof (Nat.gcd_eq_0_l _ _ g).
  pose proof (Nat.gcd_eq_0_r _ _ g). nia.
Qed.

Theorem seed_prime_preimage d a b n (hd : 0<d) (hn : 0<n) :
  exact_period d (a,b) n <-> Nat.divide d (seed_return_factor a b n) /\
    forall k t, prime_factor t -> n=k*t -> ~Nat.divide d (seed_return_factor a b k).
Proof. rewrite prime_index_period_test by assumption. now setoid_rewrite seed_return_factor_test. Qed.

Theorem seed_maximum_preimage d a b n (nz : a<>0 \/ b<>0) (per : exact_period d (a,b) n) :
  Nat.divide d (seed_return_factor a b n) /\ d<=seed_return_factor a b n /\
  exact_period (seed_return_factor a b n) (a,b) n.
Proof.
  assert (hit : Nat.divide d (seed_return_factor a b n)).
  { apply seed_return_factor_test,per,Nat.divide_refl. }
  split; [exact hit|]. split.
  - apply Nat.divide_pos_le; [apply seed_return_factor_positive; [exact nz|apply per]|exact hit].
  - apply (period_retained_iff _ _ _ _ hit per),seed_return_factor_test,Nat.divide_refl.
Qed.

Theorem seed_preimage_exists a b n (nz : a<>0 \/ b<>0) (hn : 0<n) :
  (exists d, 0<d /\ exact_period d (a,b) n) <->
    forall k t, prime_factor t -> n=k*t -> ~Nat.divide (seed_return_factor a b n) (seed_return_factor a b k).
Proof.
  pose proof (seed_return_factor_positive a b n nz hn) as pos. split.
  - intros (d & _ & per). destruct (seed_maximum_preimage d a b n nz per) as [_ [_ big]].
    apply seed_prime_preimage in big; try assumption. apply big.
  - intro misses. exists (seed_return_factor a b n). split; [exact pos|].
    apply seed_prime_preimage; try assumption. split; [apply Nat.divide_refl|exact misses].
Qed.

Definition seed_moduli_with_cuts a b n cuts :=
  filter (fun d => (multipleb d (seed_return_factor a b n) &&
    forallb (fun k => negb (multipleb d (seed_return_factor a b k))) cuts)%bool)
    (seq 1 (seed_return_factor a b n)).

Theorem seed_preimage_sieve a b n d (nz : a<>0 \/ b<>0) (hn : 0<n) cuts
    (earlier : forall k, In k cuts -> 0<k /\ k<n)
    (cover : forall k t, prime_factor t -> n=k*t -> In k cuts) :
  In d (seed_moduli_with_cuts a b n cuts) <-> 0<d /\ exact_period d (a,b) n.
Proof.
  unfold seed_moduli_with_cuts. rewrite filter_In,in_seq,Bool.andb_true_iff,multipleb_spec,forallb_forall.
  split.
  - intros [[lo hi] [hit miss]]. split; [lia|]. apply seed_prime_preimage; try lia. split; [exact hit|].
    intros k t ht eq div. specialize (miss k (cover k t ht eq)).
    apply multipleb_spec in div. rewrite div in miss. discriminate.
  - intros [hd per]. destruct (seed_maximum_preimage d a b n nz per) as [hit [le _]].
    split; [lia|]. split; [exact hit|]. intros k inside. apply Bool.negb_true_iff.
    destruct (multipleb d (seed_return_factor a b k)) eqn:h; [|reflexivity].
    apply multipleb_spec,seed_return_factor_test,per in h.
    destruct (earlier k inside) as [pos lt]. pose proof (Nat.divide_pos_le _ _ pos h). lia.
Qed.

Definition seed_period_moduli a b n :=
  seed_moduli_with_cuts a b n (filter (fun k => multipleb k n) (seq 1 (n-1))).

Theorem seed_period_moduli_complete a b n d (nz : a<>0 \/ b<>0) (hn : 0<n) :
  In d (seed_period_moduli a b n) <-> 0<d /\ exact_period d (a,b) n.
Proof.
  unfold seed_period_moduli. apply seed_preimage_sieve; try assumption.
  - intros k h. apply filter_In in h. destruct h as [inside _]. apply in_seq in inside. lia.
  - intros k t [gt _] eq. apply filter_In. split.
    + apply in_seq. nia.
    + apply multipleb_spec. exists t. nia.
Qed.

Theorem seed_period_fifteen_examples :
  seed_period_moduli 1 4 15=cons 22 nil /\ seed_period_moduli 1 5 15=nil.
Proof. vm_compute. auto. Qed.

Theorem zero_seed_preimage d n : exact_period d (0,0) n <-> n=1.
Proof.
  assert (one : exact_period d (0,0) 1) by (apply seed_period_one_iff; split; apply Nat.divide_0_r).
  split; [intro h; exact (exact_period_unique d (0,0) n 1 h one)|intros ->; exact one].
Qed.

Definition seed_divisors n := filter (fun d => multipleb d n) (seq 1 n).

Local Lemma seed_divisors_spec n d (hn : 0<n) :
  In d (seed_divisors n) <-> 0<d /\ Nat.divide d n.
Proof.
  unfold seed_divisors. rewrite filter_In,in_seq,multipleb_spec.
  split; intros [bound div]; split; try lia; auto.
  pose proof (Nat.divide_pos_le _ _ hn div). lia.
Qed.

Local Lemma seed_period_rows_distinct a b keys (nz : a<>0 \/ b<>0)
    (pos : forall k, In k keys -> 0<k) (uniq : NoDup keys) :
    NoDup (flat_map (seed_period_moduli a b) keys).
Proof.
  induction uniq as [|i keys fresh uniq ih]; simpl; [constructor|]. apply NoDup_app.
  - apply NoDup_filter, seq_NoDup.
  - apply ih. intros k hk. apply pos. now right.
  - intros d hi hj. apply in_flat_map in hj. destruct hj as [j [inside hj]].
    assert (pi : 0<i) by (apply pos; now left).
    assert (pj : 0<j) by (apply pos; now right).
    apply seed_period_moduli_complete in hi, hj; try assumption.
    destruct hi as [_ hi], hj as [_ hj].
    pose proof (exact_period_unique d (a,b) i j hi hj). subst. contradiction.
Qed.

Theorem seed_return_moduli_partition a b n (nz : a<>0 \/ b<>0) (hn : 0<n) :
  Permutation (flat_map (seed_period_moduli a b) (seed_divisors n))
    (seed_divisors (seed_return_factor a b n)).
Proof.
  pose proof (seed_return_factor_positive a b n nz hn) as gp.
  apply NoDup_Permutation.
  - apply seed_period_rows_distinct; auto.
    + intros k hk. apply seed_divisors_spec in hk; tauto.
    + apply NoDup_filter,seq_NoDup.
  - apply NoDup_filter,seq_NoDup.
  - intro d. rewrite in_flat_map,seed_divisors_spec by assumption. split.
    + intros [k [hk member]]. apply seed_divisors_spec in hk; [|assumption].
      destruct hk as [kp div]. apply seed_period_moduli_complete in member; try assumption.
      destruct member as [hd [_ hit]]. split; [exact hd|]. apply seed_return_factor_test,hit,div.
    + intros [hd div]. destruct (bounded_exact_period d hd (a,b)) as [k [kp [_ hit]]].
      assert (per : exact_period d (a,b) k) by (split; assumption).
      exists k. split.
      * apply seed_divisors_spec; [assumption|]. split; [assumption|].
        apply per,seed_return_factor_test,div.
      * apply seed_period_moduli_complete; auto.
Qed.

Theorem seed_modulus_count_sum a b n (nz : a<>0 \/ b<>0) (hn : 0<n) :
  list_sum (map (fun k => length (seed_period_moduli a b k)) (seed_divisors n)) =
    length (seed_divisors (seed_return_factor a b n)).
Proof. rewrite <- length_flat_map. apply Permutation_length,seed_return_moduli_partition; assumption. Qed.

Theorem seed_modulus_count_24_formula a b (nz : a<>0 \/ b<>0) :
  length (seed_period_moduli a b 24) + length (seed_divisors (seed_return_factor a b 12)) +
    length (seed_divisors (seed_return_factor a b 8)) =
    length (seed_divisors (seed_return_factor a b 24)) + length (seed_divisors (seed_return_factor a b 4)).
Proof.
  pose proof (seed_modulus_count_sum a b 4 nz ltac:(lia)) as h4.
  pose proof (seed_modulus_count_sum a b 8 nz ltac:(lia)) as h8.
  pose proof (seed_modulus_count_sum a b 12 nz ltac:(lia)) as h12.
  pose proof (seed_modulus_count_sum a b 24 nz ltac:(lia)) as h24.
  change (seed_divisors 4) with (1::2::4::nil) in h4.
  change (seed_divisors 8) with (1::2::4::8::nil) in h8.
  change (seed_divisors 12) with (1::2::3::4::6::12::nil) in h12.
  change (seed_divisors 24) with (1::2::3::4::6::8::12::24::nil) in h24.
  cbn [map list_sum fold_right] in h4,h8,h12,h24. lia.
Qed.

Theorem seed_modulus_count_twenty_four :
  length (seed_period_moduli 0 1 24)=10 /\ length (seed_period_moduli 2 1 24)=20.
Proof.
  pose proof (seed_modulus_count_24_formula 0 1 ltac:(lia)) as f.
  pose proof (seed_modulus_count_24_formula 2 1 ltac:(lia)) as l.
  assert (four : forall a b k, seed_return_factor a b (2*(2*k)) = fib (2*k)*seed_weight (a,b)).
  { intros a b k. apply Nat.divide_antisym.
    - apply seed_return_four_mul, seed_return_factor_test, Nat.divide_refl.
    - apply seed_return_factor_test, seed_return_four_mul, Nat.divide_refl. }
  change 24 with (2*(2*6)) in f,l. change 12 with (2*(2*3)) in f,l.
  change 8 with (2*(2*2)) in f,l. change 4 with (2*(2*1)) in f,l.
  rewrite !four in f,l.
  change (length (seed_period_moduli 0 1 24) + length (seed_divisors 8) + length (seed_divisors 3) =
    length (seed_divisors 144) + length (seed_divisors 1)) in f.
  change (length (seed_period_moduli 2 1 24) + length (seed_divisors 40) + length (seed_divisors 15) =
    length (seed_divisors 720) + length (seed_divisors 5)) in l.
  assert (F : forall z, z+4+2=15+1 -> z=10) by lia.
  assert (L : forall z, z+8+4=30+2 -> z=20) by lia.
  replace (length (seed_divisors 8)) with 4 in f by (vm_compute; reflexivity).
  replace (length (seed_divisors 3)) with 2 in f by (vm_compute; reflexivity).
  replace (length (seed_divisors 144)) with 15 in f by (vm_compute; reflexivity).
  replace (length (seed_divisors 1)) with 1 in f by (vm_compute; reflexivity).
  replace (length (seed_divisors 40)) with 8 in l by (vm_compute; reflexivity).
  replace (length (seed_divisors 15)) with 4 in l by (vm_compute; reflexivity).
  replace (length (seed_divisors 720)) with 30 in l by (vm_compute; reflexivity).
  replace (length (seed_divisors 5)) with 2 in l by (vm_compute; reflexivity).
  exact (conj (F _ f) (L _ l)).
Qed.

Local Lemma wall_power_cancel d z (hd : 0<d) (cop : Nat.gcd d z=1) j :
  forall c, Nat.divide (d^j) (z*c) -> Nat.divide (d^j) c.
Proof.
  induction j as [|j ih]; intros c h; [apply Nat.divide_1_l|].
  assert (dc : Nat.divide d c).
  { apply (Nat.gauss d z c); [eapply Nat.divide_trans; [apply Nat.divide_factor_l|exact h]|exact cop]. }
  destruct dc as [b ->]. replace (b*d) with (d*b) in * by nia.
  change (Nat.divide (d*d^j) (z*(d*b))) in h.
  replace (z*(d*b)) with (d*(z*b)) in h by nia.
  apply Nat.mul_divide_cancel_l in h; [|lia].
  apply Nat.mul_divide_mono_l, ih, h.
Qed.

Theorem odd_power_return_test d n (hd : 2<d) (odd : Nat.gcd d 2=1)
  (hit : returns d (0,1) n) j : returns (d^j) (0,1) n <-> Nat.divide (d^j) (fib n).
Proof.
  set (c:=fib (S n)-1).
  assert (step : fib (S n)=c+1) by (pose proof (delay_fib_pos n); unfold c; lia).
  apply return_gcd_test in hit. unfold return_gcd in hit. fold c in hit.
  assert (dc : Nat.divide d c) by (eapply Nat.divide_trans; [exact hit|apply Nat.gcd_divide_r]).
  assert (df : Nat.divide d (fib n)) by (eapply Nat.divide_trans; [exact hit|apply Nat.gcd_divide_l]).
  assert (product : c*(c+2)=fib n*fib (S (S n))).
  { pose proof (cassini_unit n) as h. rewrite step in h.
    remember (fib n*fib (S (S n))) as v in *. clearbody c. destruct h as [h|h]; cbn [Nat.pow] in h; [clear -h; nia|].
    assert (bad : c*(c+2)+2=v) by (clear -h; nia).
    assert (small : Nat.divide d 2).
    { apply (Nat.divide_add_cancel_r d (c*(c+2))); [apply Nat.divide_mul_l,dc|rewrite bad,Heqv; apply Nat.divide_mul_l,df]. }
    pose proof (Nat.divide_pos_le d 2 ltac:(lia) small); lia. }
  rewrite return_gcd_test. unfold return_gcd. fold c. split.
  - intro h. eapply Nat.divide_trans; [exact h|apply Nat.gcd_divide_l].
  - intro h. apply Nat.gcd_greatest; [exact h|].
    assert (cop : Nat.gcd d (c+2)=1).
    { destruct dc as [k ->]. rewrite Nat.add_comm,Nat.gcd_add_mult_diag_r. exact odd. }
    apply (wall_power_cancel d (c+2) ltac:(lia) cop j).
    rewrite Nat.mul_comm,product. now apply Nat.divide_mul_l.
Qed.

Theorem odd_power_period_retained d q (hd : 2<d) (odd : Nat.gcd d 2=1)
  (old : exact_period d (0,1) q) j :
  exact_period (d^(S j)) (0,1) q <-> Nat.divide (d^(S j)) (fib q).
Proof.
  rewrite (period_retained_iff d _ _ _ (Nat.divide_factor_l d (d^j)) old).
  exact (odd_power_return_test d q hd odd (proj2 (proj2 old q) (Nat.divide_refl q)) (S j)).
Qed.

Theorem wall_sun_sun_square_test p q (hp : 2<p) (prime : prime_factor p)
  (old : exact_period p (0,1) q) : exact_period (p^2) (0,1) q <-> Nat.divide (p^2) (fib q).
Proof.
  apply (odd_power_period_retained p q hp); [|exact old].
  destruct ((proj2 prime) _ (Nat.gcd_divide_l p 2)) as [h|h]; [exact h|].
  pose proof (Nat.gcd_divide_r p 2) as small. rewrite h in small.
  pose proof (Nat.divide_pos_le p 2 ltac:(lia) small); lia.
Qed.

Theorem reference_return_difference d a b p q (hd : 0<d) (cop : Nat.gcd a b=1)
  (per : exact_period d (a,b) p) (ref : exact_period d (reference_seed a b) q) n :
  returns d (a,b) n /\ ~ returns d (reference_seed a b) n <->
  p<>q /\ n mod 2=1 /\ Nat.divide p n.
Proof.
  split.
  - intros [hit miss]. pose proof (proj1 (proj2 per n) hit) as div.
    split; [intro e; subst q; apply miss,ref,div|]. split; [|exact div].
    destruct (Nat.eq_dec (n mod 2) 1) as [one|other]; [exact one|].
    assert (idx : n=2*(n/2)) by
      (pose proof (Nat.Div0.div_mod n 2); pose proof (Nat.mod_upper_bound n 2 ltac:(lia)); lia).
    exfalso. apply miss. rewrite idx in hit |- *. now apply (primitive_even_returns _ _ _ _ cop).
  - intros [ne [odd div]]. split; [now apply per|]. intro hit.
    destruct (primitive_period_dichotomy _ _ _ _ _ hd cop per ref) as [same|[dbl _]]; [contradiction|].
    apply ref in hit. destruct hit as [k eq]. subst q.
    assert (Nat.divide 2 n) by (exists (k*p); nia).
    apply Nat.Lcm0.mod_divide in H; lia.
Qed.

Theorem sampled_reference_difference d a b p q (hd : 0<d) (cop : Nat.gcd a b=1)
  (per : exact_period d (a,b) p) (ref : exact_period d (reference_seed a b) q) s :
  (exists j, returns d (a,b) (s*j) /\ ~ returns d (reference_seed a b) (s*j)) <->
  p<>q /\ s mod 2=1.
Proof.
  split.
  - intros [j hits]. apply (reference_return_difference _ _ _ _ _ hd cop per ref) in hits as [ne [odd _]].
    split; [exact ne|]. rewrite Nat.Div0.mul_mod in odd.
    destruct (Nat.eq_dec (s mod 2) 0) as [z|nz];
      [rewrite z in odd; discriminate|pose proof (Nat.mod_upper_bound s 2 ltac:(lia)); lia].
  - intros [ne odd]. exists p. apply (reference_return_difference _ _ _ _ _ hd cop per ref).
    destruct (primitive_period_dichotomy _ _ _ _ _ hd cop per ref) as [same|[_ hp]]; [contradiction|].
    split; [exact ne|]. split; [now rewrite Nat.Div0.mul_mod,odd,hp|apply Nat.divide_factor_r].
Qed.

Theorem first_distinguishing_observation d a b p q s (hd : 0<d) (cop : Nat.gcd a b=1)
  (per : exact_period d (a,b) p) (ref : exact_period d (reference_seed a b) q)
  (short : p<>q) (stride : s mod 2=1) :
  let t := p/Nat.gcd p s in
  0<t /\ returns d (a,b) (s*t) /\ ~ returns d (reference_seed a b) (s*t) /\
    forall j, 0<j -> returns d (a,b) (s*j) -> t<=j.
Proof.
  cbv zeta. set (t:=p/Nat.gcd p s).
  destruct (proj2 (sampled_period_formula _ _ _ per s t) eq_refl) as [pos times].
  assert (dt : Nat.divide t p) by (apply times,per,Nat.divide_factor_r).
  destruct (primitive_period_dichotomy _ _ _ _ _ hd cop per ref) as [same|[_ hp]]; [contradiction|].
  assert (ht : t mod 2=1).
  { destruct (Nat.eq_dec (t mod 2) 0) as [z|nz]; [|pose proof (Nat.mod_upper_bound t 2 ltac:(lia)); lia].
    destruct dt as [k eq]. rewrite eq,Nat.Div0.mul_mod,z,Nat.mul_0_r in hp. discriminate. }
  assert (hit : returns d (a,b) (s*t)) by now apply times,Nat.divide_refl.
  assert (odd : (s*t) mod 2=1) by now rewrite Nat.Div0.mul_mod,stride,ht.
  pose proof (proj2 (reference_return_difference _ _ _ _ _ hd cop per ref (s*t))
    (conj short (conj odd (proj1 (proj2 per _) hit)))) as [_ miss].
  repeat split; try assumption. intros j hj h. apply Nat.divide_pos_le; [exact hj|now apply times].
Qed.

Local Lemma lcm_four_residue p :
  Nat.lcm 4 p = if p mod 4 =? 0 then p else if p mod 4 =? 2 then 2*p else 4*p.
Proof.
  transitivity (4*(p/Nat.gcd (p mod 4) 4)).
  { exact (f_equal (fun g => 4*(p/g)) (eq_sym (Nat.Lcm0.gcd_mod p 4))). }
  pose proof (Nat.div_mod p 4 ltac:(lia)) as decomp.
  pose proof (Nat.mod_upper_bound p 4 ltac:(discriminate)).
  destruct (p mod 4) as [|[|[|[|r]]]] eqn:R.
  - change (4*(p/4)=p). lia.
  - change (4*(p/1)=4*p). now rewrite Nat.div_1_r.
  - change (4*(p/2)=2*p). pose proof (Nat.div_mod p 2 ltac:(lia)). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)). lia.
  - change (4*(p/1)=4*p). now rewrite Nat.div_1_r.
  - lia.
Qed.

Theorem lucas_fivefold_period_by_residue a p n (ha : 0<a) (fibp : exact_period a (0,1) p) :
  exact_period (5*a) (2,1) n <-> n=(if p mod 4 =? 0 then p else if p mod 4 =? 2 then 2*p else 4*p).
Proof.
  pose proof (lucas_fivefold_period_formula a p ha fibp) as ref.
  rewrite lcm_four_residue in ref. split; [intro h; eapply exact_period_unique; eassumption|intros ->; exact ref].
Qed.

Local Lemma fib_period_labels a p (fibp : exact_period a (0,1) p) n :
  exact_period a (0,1) n <-> n=p.
Proof. split; [intro h; eapply exact_period_unique; eassumption|intros ->; exact fibp]. Qed.

Theorem lucas_eightfold_preimage a k (ha : 0<a) :
  exact_period (5*a) (2,1) (8*k) <-> exact_period a (0,1) (8*k).
Proof.
  destruct (bounded_exact_period a ha (0,1)) as (p & hp & _ & test).
  assert (fibp : exact_period a (0,1) p) by now split.
  rewrite (lucas_fivefold_period_by_residue a p _ ha fibp), (fib_period_labels a p fibp).
  pose proof (Nat.div_mod p 4 ltac:(lia)). pose proof (Nat.mod_upper_bound p 4 ltac:(lia)).
  destruct (Nat.eqb_spec (p mod 4) 0); [tauto|]. destruct (Nat.eqb_spec (p mod 4) 2); lia.
Qed.

Theorem lucas_odd_quarter_preimage a k (ha : 0<a) :
  let t:=2*k+1 in exact_period (5*a) (2,1) (4*t) <->
    exact_period a (0,1) t \/ exact_period a (0,1) (2*t) \/ exact_period a (0,1) (4*t).
Proof.
  cbv zeta. destruct (bounded_exact_period a ha (0,1)) as (p & hp & _ & test).
  assert (fibp : exact_period a (0,1) p) by now split.
  rewrite (lucas_fivefold_period_by_residue a p _ ha fibp). setoid_rewrite (fib_period_labels a p fibp).
  pose proof (Nat.div_mod p 4 ltac:(lia)). pose proof (Nat.mod_upper_bound p 4 ltac:(lia)).
  destruct (Nat.eqb_spec (p mod 4) 0); [lia|]. destruct (Nat.eqb_spec (p mod 4) 2); lia.
Qed.

Theorem lucas_eightfold_modulus_test d k (hd : 0<d) :
  exact_period d (2,1) (8*k) <-> exact_period (d/Nat.gcd d 5) (0,1) (8*k).
Proof.
  destruct (proj2 prime_factor_five _ (Nat.gcd_divide_r d 5)) as [one|five].
  - rewrite one,Nat.div_1_r. apply lucas_period_coprime_five; assumption.
  - pose proof (Nat.gcd_divide_l d 5) as div. rewrite five in div.
    destruct div as [a ->]. rewrite five,Nat.div_mul by lia.
    rewrite Nat.mul_comm with (n:=a) (m:=5). apply lucas_eightfold_preimage. lia.
Qed.

Theorem zero_shift_iff d r n (hit : Nat.divide d (fib r)) :
  Nat.divide d (fib (r+n)) <-> Nat.divide d (fib n).
Proof.
  assert (forward : forall m, Nat.divide d (fib m) -> Nat.divide d (fib (r+m))).
  { intros m hm. pose proof (f_equal fst (zero_shift d r m hit)) as eq.
    rewrite !fib_pair in eq. unfold residue,scale_pair in eq. cbn [fst snd] in eq.
    apply Nat.Lcm0.mod_divide. rewrite eq. apply Nat.Lcm0.mod_divide.
    now apply Nat.divide_mul_r. }
  split; [|apply forward]. intro h.
  pose proof (forward _ (forward _ (forward _ h))) as h4.
  pose proof (proj2 (fib_sequence_shift_iff d (r*4)) (four_blocks_return d r hit) n) as eq.
  replace (r*4+n) with (r+(r+(r+(r+n)))) in eq by lia.
  apply Nat.Lcm0.mod_divide. rewrite <-eq. now apply Nat.Lcm0.mod_divide.
Qed.

Theorem first_hit_zero_iff d r (first : first_hit d r) n :
  Nat.divide d (fib n) <-> Nat.divide r n.
Proof.
  destruct first as (pos & hit & least).
  assert (blocks : forall k t, Nat.divide d (fib (r*k+t)) <-> Nat.divide d (fib t)).
  { induction k as [|k ih]; intro t; [now rewrite Nat.mul_0_r,Nat.add_0_l|].
    replace (r*S k+t) with (r+(r*k+t)) by nia. now rewrite (zero_shift_iff _ _ _ hit),ih. }
  pose proof (blocks (n/r) (n mod r)) as rem.
  rewrite <- (Nat.div_mod n r ltac:(lia)) in rem. rewrite rem,<- (Nat.Lcm0.mod_divide n r).
  destruct (Nat.eq_dec (n mod r) 0) as [z|nz].
  - rewrite z. split; [trivial|intros; apply Nat.divide_0_r].
  - pose proof (Nat.mod_upper_bound n r ltac:(lia)).
    split; [intro h; specialize (least (n mod r) ltac:(lia) h); lia|lia].
Qed.

Definition zero_count d t h := residue_sum h (fun j => if multipleb d (fib (t+j)) then 1 else 0).

Theorem zero_window_count d r (first : first_hit d r) t h :
  zero_count d t h=(t+h)/r-t/r.
Proof.
  unfold zero_count. transitivity (residue_sum h (fun j => if multipleb r (t+j) then 1 else 0)).
  - apply residue_sum_ext. intro j. assert (eq : multipleb d (fib (t+j))=multipleb r (t+j)).
    { apply Bool.eq_true_iff_eq. rewrite !multipleb_spec. apply first_hit_zero_iff,first. }
    now rewrite eq.
  - pose proof (quotient_telescope h r t (proj1 first)). lia.
Qed.

Theorem zero_cycle_count d r p (first : first_hit d r) (per : exact_period d (0,1) p) t :
  zero_count d t p=p/r.
Proof.
  rewrite (zero_window_count _ _ first).
  destruct (rank_divides_return d r p first (proj2 (proj2 per p) (Nat.divide_refl _))) as [k ->].
  rewrite Nat.div_add,Nat.div_mul by (destruct first; lia). lia.
Qed.

Theorem zero_cycle_multiplicity d r p (first : first_hit d r) (per : exact_period d (0,1) p) t :
  zero_count d t p=1 \/ zero_count d t p=2 \/ zero_count d t p=4.
Proof.
  rewrite (zero_cycle_count _ _ _ first per). assert (pos : 0<r) by apply first.
  destruct (rank_period_options _ _ _ first per) as [eq | [eq | eq]]; subst p.
  - left. apply Nat.div_same. lia.
  - right; left. rewrite Nat.mul_comm. apply Nat.div_mul. lia.
  - right; right. rewrite Nat.mul_comm. apply Nat.div_mul. lia.
Qed.

Theorem rank_single_test d r (hd : 2<d) (first : first_hit d r) :
  exact_period d (0,1) (if r mod 2 =? 1 then 4*r else if fib (S r) mod d =? 1 mod d then r else 2*r).
Proof.
  pose proof (Nat.div_mod r 2 ltac:(lia)) as dec. pose proof (Nat.mod_upper_bound r 2 ltac:(lia)).
  destruct (Nat.eqb_spec (r mod 2) 1) as [odd|even].
  - destruct (bounded_exact_period d ltac:(lia) (0,1)) as (p & hp & _ & test).
    assert (per : exact_period d (0,1) p) by now split.
    set (k:=r/2) in *. assert (eq : r=S(2*k)) by lia. rewrite eq in first |- *.
    replace (4*S(2*k)) with p by (pose proof (odd_rank_period _ _ _ hd first per); lia). exact per.
  - pose proof (period_from_multiplier d r ltac:(lia) first) as per.
    assert (dbl : fib (S r)^2 mod d=1 mod d).
    { apply (proj1 (zero_block_return d r 2 (proj1 (proj2 first)))).
      set (k:=r/2) in *. assert (eq : r=2*k) by lia. rewrite eq in first |- *.
      apply even_hit_double_return,first. }
    now rewrite dbl,Nat.eqb_refl,(Nat.mul_comm r 2) in per.
Qed.

Local Lemma split_lcm_two q :
  Nat.lcm 2 q = if q mod 2 =? 1 then 2*q else q.
Proof.
  transitivity (2*(q/Nat.gcd (q mod 2) 2)).
  { exact (f_equal (fun g => 2*(q/g)) (eq_sym (Nat.Lcm0.gcd_mod q 2))). }
  pose proof (Nat.div_mod q 2 ltac:(lia)). pose proof (Nat.mod_upper_bound q 2 ltac:(lia)).
  destruct (q mod 2) as [|[|r]]; [change (2*(q/2)=q);lia|change (2*(q/1)=2*q);now rewrite Nat.div_1_r|lia].
Qed.

Theorem prime_nonzero_period_dichotomy d a b q p (pr : prime_factor d) (hd : 2<d)
  (five : Nat.gcd d 5=1) (nz : ~(Nat.divide d a /\ Nat.divide d b))
  (seed : exact_period d (a,b) q) (full : exact_period d (0,1) p) :
  q=p \/ (q mod 2=1 /\ p=2*q).
Proof.
  destruct (prime_seed_period_alternatives _ _ _ _ pr nz seed) as [fib|[s [_ [root ord]]]].
  - left. exact (exact_period_unique _ _ _ _ fib full).
  - pose proof (exact_period_unique _ _ _ _ full (single_root_period _ _ _ hd five root ord)) as eq.
    rewrite split_lcm_two in eq. destruct (Nat.eqb_spec (q mod 2) 1);auto.
Qed.

Theorem prime_short_period_iff d q p (pr : prime_factor d) (hd : 2<d)
  (five : Nat.gcd d 5=1) (full : exact_period d (0,1) p) (short : q<p) :
  (exists a b, ~(Nat.divide d a /\ Nat.divide d b) /\ exact_period d (a,b) q) <->
  q mod 2=1 /\ p=2*q /\ exists s, s<d /\ (s*s) mod d=(1+s) mod d /\ scalar_order d s q.
Proof.
  split.
  - intros [a [b [nz seed]]].
    destruct (prime_nonzero_period_dichotomy _ _ _ _ _ pr hd five nz seed full) as [same|[odd twice]]; [lia|].
    split; [exact odd|]. split; [exact twice|].
    destruct (prime_seed_period_alternatives _ _ _ _ pr nz seed) as [fib|root]; [|exact root].
    pose proof (exact_period_unique _ _ _ _ fib full);lia.
  - intros [_ [_ root]]. apply (prime_nonzero_period_spectrum _ _ pr);now right.
Qed.

Theorem prime_period_four_rigidity d a b p (pr : prime_factor d) (hd : 2<d)
  (five : Nat.gcd d 5=1) (nz : ~(Nat.divide d a /\ Nat.divide d b))
  (full : exact_period d (0,1) p) (four : Nat.divide 4 p) : exact_period d (a,b) p.
Proof.
  destruct (bounded_exact_period d ltac:(lia) (a,b)) as [q [pos [_ hits]]].
  assert (seed : exact_period d (a,b) q) by (split;assumption).
  destruct (prime_nonzero_period_dichotomy _ _ _ _ _ pr hd five nz seed full) as [->|[odd twice]]; [exact seed|].
  destruct four as [k eq]. pose proof (Nat.div_mod q 2 ltac:(lia));lia.
Qed.

Theorem prime_odd_root_spectrum d s q k (pr : prime_factor d) (hd : 2<d)
  (five : Nat.gcd d 5=1) (root : (s*s) mod d=(1+s) mod d)
  (ord : scalar_order d s q) (odd : q mod 2=1) :
  (exists a b, exact_period d (a,b) k) <-> k=1 \/ k=q \/ k=2*q.
Proof.
  pose proof (single_root_period _ _ _ hd five root ord) as full.
  rewrite split_lcm_two,odd in full. cbn [Nat.eqb] in full.
  split.
  - intros [a [b seed]]. destruct (Nat.eq_dec k 1) as [one|other]; [now left|].
    assert (nz : ~(Nat.divide d a /\ Nat.divide d b)).
    { intro zero. apply other. eapply exact_period_unique; [exact seed|now apply seed_period_one_iff]. }
    pose proof (prime_nonzero_period_dichotomy _ _ _ _ _ pr hd five nz seed full);lia.
  - intros [h|[h|h]];subst k.
    + exists 0,0. apply seed_period_one_iff;split;apply Nat.divide_0_r.
    + exists 1,s. apply (geometric_seed_period d s root q);exact ord.
    + exists 0,1. exact full.
Qed.

Theorem odd_maximum_seed_test k a b d (hd : 0<d) (cop : Nat.gcd a b=1)
    (hit : returns (odd_primitive_factor (S (2*k))) (a,b) (S (2*k))) :
    exact_period d (a,b) (S (2*k)) <->
    exists u v, Nat.gcd u v=1 /\ exact_period d (u,v) (S (2*k)).
Proof.
  split; [intro per; now exists a,b|intro possible].
  apply (odd_primitive_exact_moduli d k hd) in possible as [div ref].
  assert (odd : S (2*k) mod 2=1) by
    (pose proof (Nat.Div0.div_mod (S (2*k)) 2);
     pose proof (Nat.mod_upper_bound (S (2*k)) 2 ltac:(lia)); lia).
  apply (primitive_odd_period_test _ _ _ _ hd cop odd).
  split; [eapply return_project; eassumption|exact ref].
Qed.

Theorem odd_universal_seed k :
    exists a b, Nat.gcd a b=1 /\ forall d, 0<d ->
      (exact_period d (a,b) (S (2*k)) <->
       exists u v, Nat.gcd u v=1 /\ exact_period d (u,v) (S (2*k))).
Proof.
  destruct (proj2 (odd_primitive_return_moduli _ k) (Nat.divide_refl _)) as (a & b & cop & hit).
  exists a,b. split; [exact cop|intros d hd; now apply odd_maximum_seed_test].
Qed.

Theorem coprime_row_coefficients u v m (hu:0<u) (hm:0<m) (cop:Nat.gcd u v=1) :
  exists x y l, x*u+y*v=1+m*l.
Proof.
  destruct (Nat.gcd_bezout_pos u v hu) as [x [t id]]. rewrite cop in id.
  destruct m as [|m];[lia|]. exists x,(m*t),(t*v). nia.
Qed.

Theorem displacement_row_reduction d g u v h x y l a b
  (det:u*(u+v)=v*v+h) (coeff:x*u+y*v=1+h*l) :
  (Nat.divide d (g*(u*a+v*b)) /\ Nat.divide d (g*(v*a+(u+v)*b))) <->
  (Nat.divide d (g*((x*v+y*(u+v))*b+a)) /\ Nat.divide d (g*h*b)).
Proof.
  set (A:=g*(u*a+v*b));set (B:=g*(v*a+(u+v)*b)).
  set (C:=g*((x*v+y*(u+v))*b+a));set (D:=g*h*b);set (W:=g*h*a).
  assert (wa:W+v*B=(u+v)*A).
  { unfold W,B,A. pose proof (f_equal (fun n=>g*a*n) det) as e. cbn beta in e. nia. }
  assert (db:D+v*A=u*B).
  { unfold D,A,B. pose proof (f_equal (fun n=>g*b*n) det) as e. cbn beta in e. nia. }
  assert (cf:C+l*W=x*A+y*B).
  { unfold C,W,A,B. pose proof (f_equal (fun n=>g*a*n) coeff) as e. cbn beta in e. nia. }
  assert (af:A+(v*l+y)*D=u*C).
  { unfold A,D,C. pose proof (f_equal (fun n=>g*b*v*n) coeff) as e.
    pose proof (f_equal (fun n=>g*b*y*n) det) as f. cbn beta in e,f. nia. }
  assert (bf:B+((u+v)*l)*D=v*C+x*D).
  { unfold B,D,C. pose proof (f_equal (fun n=>g*b*(u+v)*n) coeff) as e.
    pose proof (f_equal (fun n=>g*b*x*n) det) as f. cbn beta in e,f. nia. }
  assert (strip:forall n m z, n+m=z -> Nat.divide d m -> Nat.divide d z -> Nat.divide d n).
  { intros n m z eq dm dz. apply Nat.divide_add_cancel_r with m;[exact dm|now rewrite Nat.add_comm,eq]. }
  split;intros [p q].
  - assert (dw:Nat.divide d W) by (eapply strip;[exact wa|apply Nat.divide_mul_r;exact q|apply Nat.divide_mul_r;exact p]).
    split;eapply strip;[exact cf| | |exact db| |];auto using Nat.divide_add_r,Nat.divide_mul_r.
  - split;eapply strip;[exact af| | |exact bf| |];auto using Nat.divide_add_r,Nat.divide_mul_r.
Qed.

Theorem odd_return_grid_test k : exists s, forall d a b, returns d (a,b) (S (2*k)) <->
  Nat.divide d (return_gcd (S (2*k))*(s*b+a)) /\ Nat.divide d (odd_primitive_factor (S (2*k))*b).
Proof.
  set (n:=S (2*k)). set (g:=return_gcd n).
  destruct (odd_matrix_data k) as (u & v & h & gp & hp & unit & fu & cv & det & _ & val).
  fold n in gp,fu,cv,val. fold g in gp,fu,cv,val.
  assert (up:0<u) by (destruct u;[cbn in det;lia|lia]).
  destruct (coprime_row_coefficients u v h up hp unit) as (x & y & l & coeff).
  exists (x*v+y*(u+v));intros d a b. rewrite seed_return_displacements,fu,cv,val.
  replace (a*(g*u)+b*(g*v)) with (g*(u*a+v*b)) by ring.
  replace (b*(g*u)+(a+b)*(g*v)) with (g*(v*a+(u+v)*b)) by ring.
  exact (displacement_row_reduction d g u v h x y l a b det coeff).
Qed.

Theorem return_population_odd d k (hd:0<d) :
  return_population d (S (2*k))=Nat.gcd d (return_gcd (S (2*k)))*Nat.gcd d (odd_primitive_factor (S (2*k))).
Proof.
  destruct (odd_return_grid_test k) as [s test]. set (n:=S (2*k)).
  rewrite <- (shifted_grid_population d (return_gcd n) (odd_primitive_factor n) (fun b=>s*b) hd).
  apply grid_sum_ext. intros a b. assert (eq:returnsb d (a,b) n =
    (multipleb d (return_gcd n*(s*b+a)) && multipleb d (odd_primitive_factor n*b))%bool).
  { apply Bool.eq_true_iff_eq. rewrite returnsb_spec,Bool.andb_true_iff,!multipleb_spec. apply test. }
  now rewrite eq.
Qed.

Definition fixed_pair_count d n :=
  if n mod 2 =? 1 then Nat.gcd d (return_gcd n)*Nat.gcd d (odd_primitive_factor n)
  else if (n/2) mod 2 =? 1 then Nat.gcd d (fst (orbit next (2,1) (n/2)))^2
  else Nat.gcd d (fib (n/2))*Nat.gcd d (5*fib (n/2)).

Theorem return_population_formula d n (hd:0<d) :
  return_population d n=fixed_pair_count d n.
Proof.
  unfold fixed_pair_count.
  pose proof (Nat.div_mod n 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
  pose proof (Nat.div_mod (n/2) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (n/2) 2 ltac:(lia)).
  destruct (n mod 2 =? 1) eqn:odd.
  - apply Nat.eqb_eq in odd. pose proof (return_population_odd d (n/2) hd) as eq.
    now replace (S (2*(n/2))) with n in eq by lia.
  - apply Nat.eqb_neq in odd. destruct ((n/2) mod 2 =? 1) eqn:half.
    + apply Nat.eqb_eq in half. pose proof (return_population_four_plus_two d (n/2/2) hd) as eq.
      replace (S (2*(n/2/2))) with (n/2) in eq by lia.
      now replace (2*(n/2)) with n in eq by lia.
    + apply Nat.eqb_neq in half. pose proof (return_population_four_mul d (n/2/2) hd) as eq.
      replace (2*(n/2/2)) with (n/2) in eq by lia.
      now replace (2*(n/2)) with n in eq by lia.
Qed.

Definition excluded_population d n ks :=
  grid_sum d (fun a b => if (returnsb d (a,b) n && negb (existsb (returnsb d (a,b)) ks))%bool then 1 else 0).

Fixpoint exclusion_count d n ks :=
  match ks with
  | nil => fixed_pair_count d n
  | cons k rest => exclusion_count d n rest - exclusion_count d (Nat.gcd n k) rest
  end.

Theorem return_exclusion_balance d n k ks (hd:0<d) :
  excluded_population d n (cons k ks) + excluded_population d (Nat.gcd n k) ks =
    excluded_population d n ks.
Proof.
  unfold excluded_population. rewrite grid_add. apply grid_sum_ext. intros a b.
  assert (inter: returnsb d (a,b) (Nat.gcd n k) = (returnsb d (a,b) n && returnsb d (a,b) k)%bool).
  { apply Bool.eq_true_iff_eq. rewrite Bool.andb_true_iff,!returnsb_spec. apply seed_return_gcd,hd. }
  rewrite inter. cbn [existsb].
  destruct (returnsb d (a,b) n),(returnsb d (a,b) k),(existsb (returnsb d (a,b)) ks); reflexivity.
Qed.

Theorem return_exclusion_count d n ks (hd:0<d) :
  exclusion_count d n ks=excluded_population d n ks.
Proof.
  revert n. induction ks as [|k ks ih];intro n.
  - cbn [exclusion_count]. rewrite <-return_population_formula by assumption.
    unfold excluded_population,return_population. cbn [existsb negb].
    apply grid_sum_ext. intros a b. now rewrite Bool.andb_true_r.
  - cbn [exclusion_count]. rewrite !ih. pose proof (return_exclusion_balance d n k ks hd). lia.
Qed.

Theorem exact_population_sieve d n ks (hd:0<d) (hn:0<n)
  (cuts:forall k, In k ks <-> exists t, prime_factor t /\ n=k*t) :
  exact_population d n=exclusion_count d n ks.
Proof.
  rewrite return_exclusion_count by assumption. unfold exact_population,excluded_population.
  apply grid_sum_ext. intros a b.
  assert (eq:first_returnb d (a,b) n=(returnsb d (a,b) n && negb (existsb (returnsb d (a,b)) ks))%bool).
  { apply Bool.eq_true_iff_eq. rewrite first_returnb_spec,prime_index_period_test by assumption.
    rewrite Bool.andb_true_iff,Bool.negb_true_iff,<-Bool.not_true_iff_false,existsb_exists,returnsb_spec.
    split.
    - intros [hit miss]. split;[exact hit|]. intros (k & mem & yes).
      destruct (proj1 (cuts k) mem) as (t & pt & eq). apply (miss k t pt eq),returnsb_spec,yes.
    - intros [hit miss]. split;[exact hit|]. intros k t pt eq yes. apply miss.
      exists k. split;[apply cuts; eauto|now apply returnsb_spec]. }
  now rewrite eq.
Qed.

Definition population_factors n :=
  if n mod 2 =? 1 then (return_gcd n,odd_primitive_factor n)
  else if (n/2) mod 2 =? 1 then
    let l:=fst (orbit next (2,1) (n/2)) in (l,l)
  else (fib (n/2),5*fib (n/2)).

Theorem return_population_factors d n (hd:0<d) :
  return_population d n = Nat.gcd d (fst (population_factors n))*Nat.gcd d (snd (population_factors n)).
Proof.
  rewrite return_population_formula by assumption. unfold fixed_pair_count,population_factors.
  destruct (n mod 2 =? 1), ((n/2) mod 2 =? 1); cbn [fst snd Nat.pow]; rewrite ?Nat.mul_1_r; reflexivity.
Qed.

Local Lemma population_unit_divisor a b c (cp:Nat.gcd a b=1) (dv:Nat.divide c b) :
  Nat.gcd a c=1.
Proof.
  apply Nat.divide_1_r. rewrite <-cp. apply Nat.gcd_greatest;[apply Nat.gcd_divide_l|].
  eapply Nat.divide_trans;[apply Nat.gcd_divide_r|exact dv].
Qed.

Local Lemma population_cancel a b t (cp:Nat.gcd a b=1) :
  Nat.gcd (a*t) b=Nat.gcd t b.
Proof.
  apply Nat.divide_antisym.
  - apply Nat.gcd_greatest;[|apply Nat.gcd_divide_r].
    eapply Nat.gauss;[apply Nat.gcd_divide_l|].
    rewrite Nat.gcd_comm. apply (population_unit_divisor a b);[exact cp|apply Nat.gcd_divide_r].
  - apply Nat.gcd_greatest;[|apply Nat.gcd_divide_r].
    apply Nat.divide_mul_r,Nat.gcd_divide_l.
Qed.

Theorem gcd_modulus_lift d s t (hd:0<d) :
  Nat.gcd (d*t) s=Nat.gcd d s*Nat.gcd t (s/Nat.gcd d s).
Proof.
  set (g:=Nat.gcd d s).
  assert (nz:g<>0) by (unfold g;intro eq;apply Nat.gcd_eq_0 in eq;lia).
  assert (scale:forall w, Nat.divide g w -> g*(w/g)=w).
  { intros w [k eq]. rewrite eq,Nat.div_mul by assumption. apply Nat.mul_comm. }
  assert (da:g*(d/g)=d) by (apply scale,Nat.gcd_divide_l).
  assert (sb:g*(s/g)=s) by (apply scale,Nat.gcd_divide_r).
  assert (unit:Nat.gcd (d/g) (s/g)=1) by (apply Nat.gcd_div_gcd;[exact nz|reflexivity]).
  transitivity (Nat.gcd (g*((d/g)*t)) (g*(s/g))).
  - now rewrite Nat.mul_assoc,da,sb.
  - now rewrite Nat.gcd_mul_mono_l,population_cancel.
Qed.

Theorem return_population_lift d t n (hd:0<d) (ht:0<t) :
  return_population (d*t) n=return_population d n*
    (Nat.gcd t (fst (population_factors n)/Nat.gcd d (fst (population_factors n)))*
     Nat.gcd t (snd (population_factors n)/Nat.gcd d (snd (population_factors n)))).
Proof. rewrite !return_population_factors by nia. rewrite !gcd_modulus_lift by assumption. ring. Qed.

Theorem return_population_coprime_product d t n (hd:0<d) (ht:0<t) (cp:Nat.gcd d t=1) :
  return_population (d*t) n=return_population d n*return_population t n.
Proof.
  assert (split:forall s, Nat.gcd (d*t) s=Nat.gcd d s*Nat.gcd t s).
  { intro s. rewrite gcd_modulus_lift by assumption. f_equal.
    set (g:=Nat.gcd d s).
    assert (unit:Nat.gcd t g=1) by (apply (population_unit_divisor t d);[now rewrite Nat.gcd_comm|apply Nat.gcd_divide_l]).
    assert (nz:g<>0) by (unfold g;intro eq;apply Nat.gcd_eq_0 in eq;lia).
    destruct (Nat.gcd_divide_r d s) as [k eq]. fold g in eq.
    rewrite eq,Nat.div_mul by assumption. rewrite (Nat.mul_comm k g), (Nat.gcd_comm t (g*k)).
    rewrite population_cancel by (now rewrite Nat.gcd_comm). apply Nat.gcd_comm. }
  rewrite !return_population_factors by nia. rewrite !split. ring.
Qed.

Theorem return_population_prime_multiplier d p n (hd:0<d) (hp:prime_factor p) :
  return_population (d*p) n=return_population d n \/
  return_population (d*p) n=return_population d n*p \/
  return_population (d*p) n=return_population d n*p^2.
Proof.
  destruct hp as [gt pr]. rewrite return_population_lift by lia.
  destruct (pr _ (Nat.gcd_divide_l p (fst (population_factors n)/Nat.gcd d (fst (population_factors n))))) as [e|e];
  destruct (pr _ (Nat.gcd_divide_l p (snd (population_factors n)/Nat.gcd d (snd (population_factors n))))) as [f|f];
  rewrite e,f; [left|right;left|right;left|right;right];cbn [Nat.pow];ring.
Qed.

Theorem population_factors_ordered n (hn:0<n) :
  0<fst (population_factors n) /\ 0<snd (population_factors n) /\
  Nat.divide (fst (population_factors n)) (snd (population_factors n)).
Proof.
  unfold population_factors. destruct (n mod 2 =? 1) eqn:odd;cbn [fst snd].
  - apply Nat.eqb_eq in odd. pose proof (Nat.div_mod n 2 ltac:(lia)).
    destruct (odd_matrix_data (n/2)) as (a & b & h & gp & hp & _ & _ & _ & _ & _ & fac).
    replace (S (2*(n/2))) with n in * by lia. rewrite fac.
    repeat split;try nia;apply Nat.divide_factor_l.
  - apply Nat.eqb_neq in odd. pose proof (Nat.div_mod n 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
    destruct ((n/2) mod 2 =? 1);cbn [fst snd].
    + rewrite lucas_half_trace. pose proof (delay_fib_pos (n/2)). pose proof (half_fib_le (n/2)).
      repeat split;try lia;apply Nat.divide_refl.
    + assert (fp:0<fib (n/2)) by (destruct (n/2);[lia|apply delay_fib_pos]).
      repeat split;try nia;apply Nat.divide_factor_r.
Qed.

Theorem population_count_square x s (hx:0<x) :
  Nat.gcd (x*Nat.gcd x s) (s*s)=Nat.gcd x s*Nat.gcd x s.
Proof.
  set (g:=Nat.gcd x s).
  assert (nz:g<>0) by (unfold g;intro e;apply Nat.gcd_eq_0 in e;lia).
  assert (scale:forall w, Nat.divide g w -> g*(w/g)=w).
  { intros w [k eq]. rewrite eq,Nat.div_mul by assumption. apply Nat.mul_comm. }
  assert (xa:g*(x/g)=x) by (apply scale,Nat.gcd_divide_l).
  assert (sb:g*(s/g)=s) by (apply scale,Nat.gcd_divide_r).
  assert (unit:Nat.gcd (x/g) ((s/g)^2)=1) by (apply disc_square_unit,Nat.gcd_div_gcd;[exact nz|reflexivity]).
  replace (x*g) with ((g*g)*(x/g)) by nia.
  replace (s*s) with ((g*g)*((s/g)^2)) by (cbn [Nat.pow];nia).
  now rewrite Nat.gcd_mul_mono_l,unit,Nat.mul_1_r.
Qed.

Local Lemma population_gcd_of_dvd u s (dv:Nat.divide s u) : Nat.gcd u s=s.
Proof. apply Nat.gcd_unique;auto using Nat.divide_refl. Qed.

Local Lemma population_nested_gcd d s u (dv:Nat.divide s u) :
  Nat.gcd (Nat.gcd d u) s=Nat.gcd d s.
Proof. now rewrite <-Nat.gcd_assoc,(population_gcd_of_dvd u s dv). Qed.

Theorem return_population_signature d n (hd:0<d) (hn:0<n) :
  Nat.gcd (return_population d n) (fst (population_factors n)*fst (population_factors n)) =
    Nat.gcd d (fst (population_factors n))*Nat.gcd d (fst (population_factors n)).
Proof.
  destruct (population_factors_ordered n hn) as (_ & _ & dv).
  set (s:=fst (population_factors n)) in *. set (u:=snd (population_factors n)) in *.
  assert (pos:0<Nat.gcd d u) by (apply Nat.neq_0_lt_0; intro e; apply Nat.gcd_eq_0 in e;lia).
  pose proof (population_count_square (Nat.gcd d u) s pos) as eq.
  rewrite (population_nested_gcd d s u dv) in eq.
  rewrite return_population_factors by assumption. fold s u.
  now rewrite (Nat.mul_comm (Nat.gcd d s) (Nat.gcd d u)).
Qed.

Theorem return_population_equal_iff d e n (hd:0<d) (he:0<e) (hn:0<n) :
  return_population d n=return_population e n <->
    Nat.gcd d (snd (population_factors n))=Nat.gcd e (snd (population_factors n)).
Proof.
  destruct (population_factors_ordered n hn) as (_ & _ & dv).
  set (s:=fst (population_factors n)) in *. set (u:=snd (population_factors n)) in *.
  split; intro eq.
  - pose proof (return_population_signature d n hd hn) as sd.
    rewrite eq,return_population_signature in sd by assumption. fold s in sd.
    assert (same:Nat.gcd d s=Nat.gcd e s) by nia.
    assert (nz:Nat.gcd e s<>0) by (intro z;apply Nat.gcd_eq_0 in z;lia).
    rewrite !return_population_factors in eq by assumption. fold s u in eq. nia.
  - pose proof (f_equal (fun z=>Nat.gcd z s) eq) as small. cbn beta in small.
    rewrite !population_nested_gcd in small by assumption.
    rewrite !return_population_factors by assumption. fold s u. now rewrite eq,small.
Qed.

Theorem return_population_maximum d n (hd:0<d) (hn:0<n) :
  return_population d n<=fst (population_factors n)*snd (population_factors n) /\
  (return_population d n=fst (population_factors n)*snd (population_factors n) <->
     Nat.divide (snd (population_factors n)) d).
Proof.
  destruct (population_factors_ordered n hn) as (hs & hu & dv).
  set (s:=fst (population_factors n)) in *. set (u:=snd (population_factors n)) in *.
  pose proof (return_population_factors u n hu) as peak. fold s u in peak.
  rewrite population_gcd_of_dvd, Nat.gcd_diag in peak by assumption.
  split.
  - rewrite return_population_factors by assumption. apply Nat.mul_le_mono;apply Nat.divide_pos_le;
      auto using Nat.gcd_divide_r.
  - rewrite <-peak,return_population_equal_iff by assumption. fold u. rewrite Nat.gcd_diag.
    split;[intro eq;rewrite <-eq at 1;apply Nat.gcd_divide_l|apply population_gcd_of_dvd].
Qed.

Theorem return_population_modulus_period n h (hn:0<n) :
  (forall d, 0<d -> return_population (d+h) n=return_population d n) <->
    Nat.divide (snd (population_factors n)) h.
Proof.
  set (u:=snd (population_factors n)). destruct (population_factors_ordered n hn) as (_ & hu & _). fold u in hu.
  split.
  - intro all. specialize (all u hu). apply return_population_equal_iff in all;try lia.
    fold u in all. rewrite Nat.gcd_diag in all.
    assert (dv:Nat.divide u (u+h)) by (rewrite <-all at 1; apply Nat.gcd_divide_l).
    now apply (Nat.divide_add_cancel_r u u h (Nat.divide_refl u)).
  - intros [k eq] d hd. apply return_population_equal_iff;try lia. fold u. rewrite eq.
    rewrite (Nat.gcd_comm (d+k*u) u),(Nat.gcd_comm d u).
    clear eq. induction k;[cbn;now rewrite Nat.add_0_r|]. rewrite Nat.mul_succ_l.
    replace (d+(k*u+u)) with ((d+k*u)+u) by lia. now rewrite Nat.gcd_add_diag_r.
Qed.

Theorem return_population_inverse_class d e n (hd:0<d) (he:0<e) (hn:0<n)
  (dv:Nat.divide e (snd (population_factors n))) :
  return_population d n=e*Nat.gcd e (fst (population_factors n)) <->
    Nat.gcd d (snd (population_factors n))=e.
Proof.
  assert (fixe:Nat.gcd e (snd (population_factors n))=e)
    by (rewrite Nat.gcd_comm;now apply population_gcd_of_dvd).
  pose proof (return_population_factors e n he) as reduced.
  rewrite fixe,Nat.mul_comm in reduced.
  now rewrite <-reduced,return_population_equal_iff,fixe by assumption.
Qed.
