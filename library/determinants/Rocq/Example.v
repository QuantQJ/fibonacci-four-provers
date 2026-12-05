From Stdlib Require Import ZArith Lia Ring.
Open Scope Z_scope.

Definition follows (p q : Z) (u : nat -> Z) :=
  forall n, u (S (S n)) = p*u (S n) + q*u n.
Definition det (u v : nat -> Z) n := u n*v (S n) - u (S n)*v n.
Notation power x n := (Z.pow x (Z.of_nat n)) (only parsing).

Section Transport.
Variables (p q : Z) (u v : nat -> Z).
Hypotheses (hu : follows p q u) (hv : follows p q v).

Theorem det_step n : det u v (S n) = -q * det u v n.
Proof. unfold det. rewrite hu, hv. ring. Qed.
Theorem det_shift n k : det u v (n+k)%nat = power (-q) k * det u v n.
Proof.
  induction k as [|k ih]; [rewrite Nat.add_0_r; change (det u v n = 1*det u v n); ring|].
  rewrite Nat.add_succ_r, det_step, ih, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.
Theorem det_initial n : det u v n = power (-q) n * (u 0%nat*v 1%nat-u 1%nat*v 0%nat).
Proof. exact (det_shift 0%nat n). Qed.
Theorem det_zero_persists n k : det u v n = 0 -> det u v (n+k)%nat = 0.
Proof. intro zero. rewrite det_shift, zero. ring. Qed.
End Transport.

Theorem cassini_general p q u (hu : follows p q u) n :
  u n*u (S (S n)) - u (S n)^2 = power (-q) n * (u 0%nat*u 2%nat - u 1%nat^2).
Proof.
  pose proof (det_initial p q u (fun i => u (S i)) hu (fun i => hu (S i)) n) as h.
  unfold det in h. change (u n*u (S (S n))-u (S n)*u (S n) =
    power (-q) n*(u 0%nat*u 2%nat-u 1%nat*u 1%nat)) in h.
  rewrite !Z.pow_2_r; exact h.
Qed.
Theorem quadratic_invariant p q u (hu : follows p q u) n :
  u (S n)^2-p*u n*u (S n)-q*u n^2 =
  power (-q) n * (u 1%nat^2-p*u 0%nat*u 1%nat-q*u 0%nat^2).
Proof.
  pose proof (cassini_general p q u hu n) as h.
  rewrite (hu n), (hu 0%nat) in h. replace (u (S n)^2-p*u n*u (S n)-q*u n^2) with (-(u n*(p*u (S n)+q*u n)-u (S n)^2)) by ring.
  rewrite h. ring.
Qed.

Fixpoint seq (a b : Z) (n : nat) : Z :=
  match n with O => a | S j => match j with O => b | S i => seq a b i + seq a b j end end.
Definition fib := seq 0 1.
Definition lucas := seq 2 1.
Theorem seq_follows a b : follows 1 1 (seq a b).
Proof. intro n. change (seq a b n + seq a b (S n) = 1*seq a b (S n)+1*seq a b n). ring. Qed.

Theorem fib_cassini n : fib n*fib (S (S n))-fib (S n)^2 = -(power (-1) n).
Proof. rewrite (cassini_general 1 1 fib (seq_follows 0 1)).
  change (power (-1) n*(-1) = -(power (-1) n)). ring.
Qed.
Theorem lucas_cassini n : lucas n*lucas (S (S n))-lucas (S n)^2 = 5*power (-1) n.
Proof. rewrite (cassini_general 1 1 lucas (seq_follows 2 1)).
  change (power (-1) n*5 = 5*power (-1) n). ring.
Qed.
Theorem fib_lucas_det n : det fib lucas n = -2*power (-1) n.
Proof. rewrite (det_initial 1 1 fib lucas (seq_follows 0 1) (seq_follows 2 1)).
  change (power (-1) n*(-2) = -2*power (-1) n). ring.
Qed.
Theorem docagne m n :
  fib (m+n)%nat*fib (S n) - fib (S (m+n))*fib n = power (-1) n*fib m.
Proof.
  assert (shifted : follows 1 1 (fun i => fib (m+i)%nat)).
  { intro i. rewrite !Nat.add_succ_r. apply (seq_follows 0 1). }
  pose proof (det_initial 1 1 _ _ shifted (seq_follows 0 1) n) as h.
  unfold det in h. rewrite !Nat.add_succ_r, Nat.add_0_r in h.
  change (fib (m+n)%nat*fib (S n) - fib (S (m+n))*fib n =
    power (-1) n*(fib m*1 - fib (S m)*0)) in h.
  rewrite h. ring.
Qed.

Theorem det_gap u v (hu : follows 1 1 u) (hv : follows 1 1 v) n r :
  u n*v (n+r)%nat-u (n+r)%nat*v n = fib r*det u v n.
Proof.
  set (D := fun k : nat => u n*v (n+k)%nat-u (n+k)%nat*v n).
  assert (rec : forall k, D (S (S k)) = D k + D (S k)).
  { intro k. unfold D. rewrite !Nat.add_succ_r, hu, hv. ring. }
  assert (pair : forall k, D k = fib k*det u v n /\ D (S k) = fib (S k)*det u v n).
  { intro k; induction k as [|k [first second]].
    - unfold D, det. rewrite Nat.add_0_r, Nat.add_1_r.
      cbn [fib seq]. split; ring.
    - split; [exact second|]. rewrite rec, first, second.
      change (fib k*det u v n + fib (S k)*det u v n = (fib k+fib (S k))*det u v n).
      ring. }
  exact (proj1 (pair r)).
Qed.
Theorem vajda n i j :
  fib (n+i)%nat*fib (n+j)%nat - fib n*fib (n+i+j)%nat = power (-1) n*fib i*fib j.
Proof.
  assert (shifted : follows 1 1 (fun k => fib (i+k)%nat)).
  { intro k. rewrite !Nat.add_succ_r. apply (seq_follows 0 1). }
  pose proof (det_gap _ _ shifted (seq_follows 0 1) n j) as gap.
  unfold det in gap. rewrite Nat.add_succ_r, Nat.add_assoc in gap.
  fold fib in gap. rewrite (docagne i n) in gap. rewrite (Nat.add_comm n i).
  replace (fib n*fib (i+n+j)%nat) with (fib (i+n+j)%nat*fib n) by ring.
  rewrite gap. ring.
Qed.
Theorem catalan n r :
  fib (n+r)%nat^2-fib n*fib (n+2*r)%nat = power (-1) n*fib r^2.
Proof. replace (n+2*r)%nat with (n+r+r)%nat by lia.
  rewrite !Z.pow_2_r, (vajda n r r). ring.
Qed.

Definition cross a b c d := b*c-a*d.
Definition inside a b p q c d := 0<cross a b p q /\ 0<cross p q c d.
Definition between a b p q c d := inside a b p q c d \/ inside c d p q a b.

Theorem neighbor_coordinates a b c d p q (unit : cross a b c d=1) :
  p=a*cross p q c d+c*cross a b p q /\ q=b*cross p q c d+d*cross a b p q.
Proof.
  assert (id : forall x, x=x*cross a b c d) by (intro x; rewrite unit; ring).
  split; [rewrite (id p) at 1 | rewrite (id q) at 1]; unfold cross; ring.
Qed.
Theorem neighbor_inverse a b c d u v (unit : cross a b c d=1) :
  cross (a*u+c*v) (b*u+d*v) c d=u /\ cross a b (a*u+c*v) (b*u+d*v)=v.
Proof.
  split; [transitivity (u*cross a b c d) | transitivity (v*cross a b c d)];
    first [rewrite unit; ring | unfold cross; ring].
Qed.
Theorem interval_parameterization a b c d p q (unit : cross a b c d=1) :
  inside a b p q c d <-> exists u v, 0<u /\ 0<v /\ p=a*u+c*v /\ q=b*u+d*v.
Proof.
  split.
  - intros [l r]. exists (cross p q c d), (cross a b p q).
    split; [exact r|]. split; [exact l|]. apply neighbor_coordinates, unit.
  - intros (u & v & hu & hv & -> & ->).
    destruct (neighbor_inverse a b c d u v unit) as [r l]. unfold inside. now rewrite l,r.
Qed.
Theorem mediant_children a b c d :
  cross a b (a+c) (b+d)=cross a b c d /\ cross (a+c) (b+d) c d=cross a b c d.
Proof. unfold cross; split; ring. Qed.
Theorem mediant_compare a b c d p q :
  cross (a+c) (b+d) p q = cross a b p q-cross p q c d.
Proof. unfold cross; ring. Qed.
Theorem neighbor_minimum a b c d p q (hb : 0<b) (hd : 0<d)
  (unit : cross a b c d=1) (gap : inside a b p q c d) :
  b+d<=q /\ (q=b+d -> p=a+c).
Proof.
  apply (interval_parameterization a b c d p q unit) in gap.
  destruct gap as (u & v & hu & hv & hp & hq).
  assert (bu : 0<=b*(u-1)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (dv : 0<=d*(v-1)) by (apply Z.mul_nonneg_nonneg; lia).
  split; [nia|]. intro eq.
  assert (u=1) by (destruct (Z.eq_dec u 1); [assumption|assert (0<b*(u-1)) by (apply Z.mul_pos_pos; lia); nia]).
  assert (v=1) by (destruct (Z.eq_dec v 1); [assumption|assert (0<d*(v-1)) by (apply Z.mul_pos_pos; lia); nia]).
  subst u v. lia.
Qed.
Local Lemma oriented a b c d p q (hb : 0<b) (hd : 0<d) (hq : 0<q)
  (gap : inside a b p q c d) : 0<cross a b c d.
Proof.
  destruct gap as [l r].
  assert (eq : q*cross a b c d=b*cross p q c d+d*cross a b p q) by (unfold cross; ring).
  pose proof (Z.mul_pos_pos _ _ hb r). pose proof (Z.mul_pos_pos _ _ hd l).
  destruct (Z_le_gt_dec (cross a b c d) 0); [|lia].
  assert (0<=q*(-cross a b c d)) by (apply Z.mul_nonneg_nonneg; lia). nia.
Qed.
Theorem unsigned_minimum a b c d p q (hb : 0<b) (hd : 0<d) (hq : 0<q)
  (unit : cross a b c d=1 \/ cross a b c d= -1) (gap : between a b p q c d) :
  b+d<=q /\ (q=b+d -> p=a+c).
Proof.
  destruct gap as [fw|bw].
  - pose proof (oriented _ _ _ _ _ _ hb hd hq fw). apply (neighbor_minimum a b c d p q); try assumption; lia.
  - pose proof (oriented _ _ _ _ _ _ hd hb hq bw).
    assert (swap : cross c d a b = -cross a b c d) by (unfold cross; ring).
    assert (one : cross c d a b=1) by lia.
    pose proof (neighbor_minimum c d a b p q hd hb one bw). lia.
Qed.
Local Lemma fib_positive n : 0<fib (S n).
Proof.
  enough (pair : 0<fib (S n) /\ 0<fib (S (S n))) by tauto.
  induction n as [|n [a b]]; [vm_compute; auto|].
  split; [exact b|]. change (0<fib (S n)+fib (S (S n))). lia.
Qed.
Theorem fib_fraction_unit n :
  cross (fib (S (S n))) (fib (S n)) (fib (S (S (S n)))) (fib (S (S n)))=power (-1) n.
Proof.
  pose proof (fib_cassini (S n)) as h.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r, Z.pow_2_r in h by lia. unfold cross. lia.
Qed.
Local Lemma unit_sign n : power (-1) n=1 \/ power (-1) n= -1.
Proof. induction n; [now left|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. Qed.
Definition fib_gap n p q :=
  between (fib (S (S n))) (fib (S n)) p q (fib (S (S (S n)))) (fib (S (S n))).
Theorem fib_mediant_inside n : fib_gap n (fib (S (S (S (S n))))) (fib (S (S (S n)))).
Proof.
  pose proof (mediant_children (fib (S (S n))) (fib (S n)) (fib (S (S (S n)))) (fib (S (S n)))) as [l r].
  rewrite fib_fraction_unit in l,r.
  set (a:=fib (S (S n))) in *.
  set (b:=fib (S n)) in *.
  set (c:=fib (S (S (S n)))) in *.
  change (between a b (a+c) (b+a) c a).
  destruct (unit_sign n); [left|right]; unfold inside, cross in *; split; nia.
Qed.
Theorem fib_fraction_minimum n p q (hq : 0<q) (gap : fib_gap n p q) :
  fib (S (S (S n)))<=q /\ (q=fib (S (S (S n))) -> p=fib (S (S (S (S n))))).
Proof.
  apply (unsigned_minimum (fib (S (S n))) (fib (S n)) (fib (S (S (S n)))) (fib (S (S n))) p q (fib_positive n) (fib_positive (S n)) hq); [|exact gap].
  rewrite fib_fraction_unit. apply unit_sign.
Qed.
Theorem fib_fraction_threshold n cap :
  (exists p q, 0<q /\ q<=cap /\ fib_gap n p q) <-> fib (S (S (S n)))<=cap.
Proof.
  split.
  - intros (p & q & hq & bound & gap). pose proof (fib_fraction_minimum n p q hq gap). lia.
  - intro bound. eexists; eexists. split; [apply (fib_positive (S (S n)))|].
    split; [exact bound|apply fib_mediant_inside].
Qed.

Theorem denominator_spectrum a b c d q (unit : cross a b c d=1) :
  (exists p, inside a b p q c d) <-> exists i j, 0<=i /\ 0<=j /\ q=b+d+b*i+d*j.
Proof.
  split.
  - intros [p gap]. apply (interval_parameterization a b c d p q unit) in gap.
    destruct gap as (u & v & hu & hv & hp & hq).
    exists (u-1), (v-1). repeat split; lia || nia.
  - intros (i & j & hi & hj & eq). exists (a*(i+1)+c*(j+1)).
    apply (interval_parameterization a b c d _ q unit). exists (i+1), (j+1).
    repeat split; try lia; nia.
Qed.
Theorem coordinate_divisors a b c d u v k (unit : cross a b c d=1) :
  ((k | a*u+c*v) /\ (k | b*u+d*v)) <-> ((k | u) /\ (k | v)).
Proof.
  split.
  - intros [[x hp] [y hq]]. destruct (neighbor_inverse a b c d u v unit) as [r l].
    unfold cross in r,l. rewrite hp,hq in r,l.
    split; [exists (y*c-x*d); rewrite <- r | exists (b*x-a*y); rewrite <- l]; ring.
  - intros [[x ->] [y ->]]. split; [exists (a*x+c*y) | exists (b*x+d*y)]; ring.
Qed.
Theorem second_denominator a b c d (hb : 0<b) (hd : 0<d) (unit : cross a b c d=1) :
  (exists p, inside a b p (b+d+Z.min b d) c d) /\
  forall p q, inside a b p q c d -> b+d<q -> b+d+Z.min b d<=q.
Proof.
  split.
  - apply (denominator_spectrum a b c d _ unit). destruct (Z_le_gt_dec b d).
    + exists 1,0. rewrite Z.min_l by lia. repeat split; lia.
    + exists 0,1. rewrite Z.min_r by lia. repeat split; lia.
  - intros p q gap strict. assert (has : exists p, inside a b p q c d) by (now exists p).
    apply (denominator_spectrum a b c d q unit) in has.
    destruct has as (i & j & hi & hj & eq).
    destruct (Z.eq_dec i 0) as [->|nz].
    + assert (0<j) by (destruct (Z.eq_dec j 0); subst; nia).
      assert (0<=d*(j-1)) by (apply Z.mul_nonneg_nonneg; lia).
      pose proof (Z.le_min_r b d). nia.
    + assert (0<=b*(i-1)) by (apply Z.mul_nonneg_nonneg; lia).
      pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ hd) hj).
      pose proof (Z.le_min_l b d). nia.
Qed.

From Stdlib Require Import List.
Import ListNotations.

Fixpoint weights (path : list bool) : Z*Z :=
  match path with
  | [] => (1,1)
  | side::rest => let '(u,v) := weights rest in if side then (u,u+v) else (u+v,v)
  end.
Fixpoint search (fuel : nat) (u v : Z) : list bool :=
  match fuel with
  | O => []
  | S n => if v <? u then false :: search n (u-v) v
           else if u <? v then true :: search n u (v-u) else []
  end.
Fixpoint walk (path : list bool) (a b c d : Z) : Z*Z :=
  match path with
  | [] => (a+c,b+d)
  | true::rest => walk rest (a+c) (b+d) c d
  | false::rest => walk rest a b (a+c) (b+d)
  end.
Definition primitive (p q : Z) := forall k, 0<k -> (k | p) -> (k | q) -> k=1.

Theorem weights_positive path : 0<fst (weights path) /\ 0<snd (weights path).
Proof.
  induction path as [|side rest ih]; [cbn; lia|].
  cbn [weights]. destruct (weights rest) as [u v]. destruct side; cbn in *; lia.
Qed.
Theorem search_weights path : forall fuel, (length path<=fuel)%nat ->
  search fuel (fst (weights path)) (snd (weights path))=path.
Proof.
  induction path as [|side rest ih]; intros fuel bound.
  - destruct fuel; reflexivity.
  - destruct fuel as [|n]; [cbn in bound; lia|].
    pose proof (weights_positive rest) as pos.
    cbn [length] in bound. specialize (ih n ltac:(lia)).
    cbn [weights]. destruct (weights rest) as [u v]. cbn in ih,pos.
    destruct side; cbn [fst snd search].
    + rewrite (proj2 (Z.ltb_ge (u+v) u) ltac:(lia)), (proj2 (Z.ltb_lt u (u+v)) ltac:(lia)).
      replace (u+v-u) with v by lia. now rewrite ih.
    + rewrite (proj2 (Z.ltb_lt v (u+v)) ltac:(lia)).
      replace (u+v-v) with u by lia. now rewrite ih.
Qed.
Theorem weights_injective x y : weights x=weights y -> x=y.
Proof.
  intro eq. set (n:=(length x+length y)%nat).
  pose proof (search_weights x n ltac:(unfold n;lia)) as hx.
  pose proof (search_weights y n ltac:(unfold n;lia)) as hy. congruence.
Qed.
Theorem search_reconstruct fuel : forall u v, 0<u -> 0<v -> primitive u v ->
  u+v<=Z.of_nat fuel+1 -> weights (search fuel u v)=(u,v).
Proof.
  induction fuel as [|n ih]; intros u v hu hv red bound; [lia|].
  cbn [search]. destruct (v <? u) eqn:l.
  - apply Z.ltb_lt in l. assert (r : primitive (u-v) v).
    { intros k hk hd hkv. apply red; try assumption.
      replace u with ((u-v)+v) by lia. now apply Z.divide_add_r. }
    pose proof (ih (u-v) v ltac:(lia) hv r ltac:(lia)) as back.
    cbn [weights]. rewrite back. f_equal; lia.
  - apply Z.ltb_ge in l. destruct (u <? v) eqn:h.
    + apply Z.ltb_lt in h. assert (r : primitive u (v-u)).
      { intros k hk hku hd. apply red; try assumption.
        replace v with ((v-u)+u) by lia. now apply Z.divide_add_r. }
      pose proof (ih u (v-u) hu ltac:(lia) r ltac:(lia)) as back.
      cbn [weights]. rewrite back. f_equal; lia.
    + apply Z.ltb_ge in h. assert (u=v) by lia. subst v.
      specialize (red u hu (Z.divide_refl _) (Z.divide_refl _)). now subst u.
Qed.
Theorem weights_primitive path : primitive (fst (weights path)) (snd (weights path)).
Proof.
  induction path as [|side rest ih].
  - intros k hk h1 _. apply Z.divide_pos_le in h1; cbn in *; lia.
  - cbn [weights]. destruct (weights rest) as [u v]. cbn in ih.
    destruct side; cbn; intros k hk hl hr; apply (ih k hk); try assumption.
    + replace v with ((u+v)-u) by lia. now apply Z.divide_sub_r.
    + replace u with ((u+v)-v) by lia. now apply Z.divide_sub_r.
Qed.
Theorem walk_coordinates path : forall a b c d,
  walk path a b c d=(a*fst (weights path)+c*snd (weights path),b*fst (weights path)+d*snd (weights path)).
Proof.
  induction path as [|side rest ih]; intros a b c d.
  - cbn; f_equal; ring.
  - destruct side; cbn [walk weights]; rewrite ih; destruct (weights rest) as [u v]; cbn; f_equal; ring.
Qed.
Definition fraction_path a b p q c d :=
  let u:=cross p q c d in let v:=cross a b p q in search (Z.to_nat (u+v)) u v.

Theorem fraction_search a b c d p q (unit : cross a b c d=1)
  (gap : inside a b p q c d) (red : primitive p q) : walk (fraction_path a b p q c d) a b c d=(p,q).
Proof.
  unfold fraction_path. destruct gap as [hv hu].
  destruct (neighbor_coordinates a b c d p q unit) as [hp hq].
  set (u:=cross p q c d) in *. set (v:=cross a b p q) in *.
  assert (prim : primitive u v).
  { intros k hk hku hkv. destruct (proj2 (coordinate_divisors a b c d u v k unit) (conj hku hkv)) as [h1 h2].
    apply red; [exact hk | rewrite hp; exact h1 | rewrite hq; exact h2]. }
  rewrite walk_coordinates, search_reconstruct; try assumption.
  - cbn. congruence.
  - rewrite Z2Nat.id by lia. lia.
Qed.
Theorem walk_injective a b c d (unit : cross a b c d=1) x y :
  walk x a b c d=walk y a b c d -> x=y.
Proof.
  rewrite !walk_coordinates. intro eq. injection eq as hp hq.
  apply weights_injective.
  destruct (weights x) as [u v], (weights y) as [s t]. cbn in hp,hq.
  pose proof (neighbor_inverse a b c d u v unit) as h.
  pose proof (neighbor_inverse a b c d s t unit) as g.
  rewrite hp,hq in h. destruct h,g. congruence.
Qed.
Theorem walk_range a b c d p q (unit : cross a b c d=1) :
  (exists path, walk path a b c d=(p,q)) <-> inside a b p q c d /\ primitive p q.
Proof.
  split.
  - intros [path eq]. pose proof (weights_positive path) as pos.
    pose proof (weights_primitive path) as prim. rewrite walk_coordinates in eq.
    destruct (weights path) as [u v]. cbn in eq,pos,prim. injection eq as hp hq. subst p q.
    split.
    + apply (interval_parameterization a b c d _ _ unit). exists u,v. tauto.
    + intros k hk hp hq. pose proof (proj1 (coordinate_divisors a b c d u v k unit) (conj hp hq)) as h.
      apply (prim k hk); tauto.
  - intros [gap red]. eexists. now apply fraction_search.
Qed.

Fixpoint zigzag (n : nat) (side : bool) : list bool :=
  match n with O => [] | S k => side :: zigzag k (negb side) end.
Theorem zigzag_weights n :
  weights (zigzag n true)=(fib (S n),fib (S (S n))) /\
  weights (zigzag n false)=(fib (S (S n)),fib (S n)).
Proof.
  induction n as [|n [r l]]; [split; reflexivity|].
  cbn [zigzag negb weights]. rewrite r,l.
  change ((fib (S (S n)),fib (S (S n))+fib (S n))=(fib (S (S n)),fib (S n)+fib (S (S n))) /\
          (fib (S n)+fib (S (S n)),fib (S (S n)))=(fib (S n)+fib (S (S n)),fib (S (S n)))).
  split; [f_equal; ring|reflexivity].
Qed.
Theorem zigzag_fractions n :
  walk (zigzag n true) 1 1 2 1=(fib (S (S (S (S n)))),fib (S (S (S n)))).
Proof.
  rewrite walk_coordinates, (proj1 (zigzag_weights n)).
  change ((1*fib (S n)+2*fib (S (S n)),1*fib (S n)+1*fib (S (S n)))=
    (fib (S (S n))+(fib (S n)+fib (S (S n))),fib (S n)+fib (S (S n)))).
  f_equal; ring.
Qed.

Theorem zigzag_length n : forall side, length (zigzag n side)=n.
Proof. induction n; intro side; cbn; [reflexivity|now rewrite IHn]. Qed.

Theorem weights_envelope path :
  fst (weights path)<=fib (S (S (length path))) /\ snd (weights path)<=fib (S (S (length path))) /\
  fst (weights path)+snd (weights path)<=fib (S (S (S (length path)))).
Proof.
  induction path as [|side rest ih]; [change (1<=1 /\ 1<=1 /\ 1+1<=2); lia|].
  pose proof (weights_positive rest) as pos. cbn [weights length].
  set (n:=length rest) in *. destruct (weights rest) as [u v]. cbn [fst snd] in ih,pos.
  assert (step : fib (S (S (S (S n))))=fib (S (S n))+fib (S (S (S n)))) by reflexivity.
  destruct side; cbn [fst snd]; lia.
Qed.
Definition peak n b d := Z.min b d*fib (S n)+Z.max b d*fib (S (S n)).
Theorem walk_denominator_bound path a b c d (hb : 0<=b) (hd : 0<=d) :
  snd (walk path a b c d)<=peak (length path) b d.
Proof.
  destruct (weights_envelope path) as [x [y sum]]. rewrite walk_coordinates. cbn [snd].
  set (n:=length path) in *. set (u:=fst (weights path)) in *. set (v:=snd (weights path)) in *.
  change (u+v<=fib (S n)+fib (S (S n))) in sum.
  unfold peak. destruct (Z_le_gt_dec b d) as [ord|ord].
  - rewrite Z.min_l,Z.max_r by lia.
    pose proof (Z.mul_le_mono_nonneg_l _ _ _ hb sum).
    pose proof (Z.mul_le_mono_nonneg_l _ _ (d-b) ltac:(lia) y). nia.
  - rewrite Z.min_r,Z.max_l by lia.
    pose proof (Z.mul_le_mono_nonneg_l _ _ _ hd sum).
    pose proof (Z.mul_le_mono_nonneg_l _ _ (b-d) ltac:(lia) x). nia.
Qed.
Theorem walk_denominator_maximum n a b c d (hb : 0<=b) (hd : 0<=d) :
  (exists path, length path=n /\ snd (walk path a b c d)=peak n b d) /\
  forall path, length path=n -> snd (walk path a b c d)<=peak n b d.
Proof.
  split.
  - destruct (Z_le_gt_dec b d).
    + exists (zigzag n true). split; [apply zigzag_length|].
      rewrite walk_coordinates, (proj1 (zigzag_weights n)). unfold peak.
      rewrite Z.min_l,Z.max_r by lia. reflexivity.
    + exists (zigzag n false). split; [apply zigzag_length|].
      rewrite walk_coordinates, (proj2 (zigzag_weights n)). unfold peak.
      rewrite Z.min_r,Z.max_l by lia. cbn [snd fst]. ring.
  - intros path <-. apply walk_denominator_bound; assumption.
Qed.

Theorem pell_bracket_errors d x y (unit : x^2-d*y^2=1) :
  cross (d*y) x x y=1 /\ (d*y)^2-d*x^2= -d.
Proof. split; [unfold cross; nia|replace ((d*y)^2-d*x^2) with (-d*(x^2-d*y^2)) by ring; rewrite unit; ring]. Qed.

Theorem pell_bracket_norm d x y u v (unit : x^2-d*y^2=1) :
  (d*y*u+x*v)^2-d*(x*u+y*v)^2=v^2-d*u^2.
Proof. replace ((d*y*u+x*v)^2-d*(x*u+y*v)^2) with ((v^2-d*u^2)*(x^2-d*y^2)) by ring.
  rewrite unit. ring. Qed.

Theorem pell_bracket_parameterization d x y p q r (unit : x^2-d*y^2=1) :
  inside (d*y) x p q x y /\ p^2-d*q^2=r <->
  exists u v, 0<u /\ 0<v /\ p=d*y*u+x*v /\ q=x*u+y*v /\ v^2-d*u^2=r.
Proof. pose proof (interval_parameterization _ _ _ _ p q (proj1 (pell_bracket_errors d x y unit))) as coords.
  split.
  - intros [gap hr]. apply coords in gap. destruct gap as (u & v & hu & hv & -> & ->).
    exists u,v. rewrite (pell_bracket_norm _ _ _ _ _ unit) in hr. auto.
  - intros (u & v & hu & hv & hp & hq & hr). split.
    + apply coords. exists u,v. auto.
    + rewrite hp,hq,(pell_bracket_norm _ _ _ _ _ unit). exact hr.
Qed.

Theorem pell_bracket_minimum d x y (hx : 0<x) (hy : 0<y) (unit : x^2-d*y^2=1) :
  inside (d*y) x (d*y+x) (x+y) x y /\
  forall p q, inside (d*y) x p q x y -> x+y<=q /\ (q=x+y -> p=d*y+x).
Proof. destruct (pell_bracket_errors d x y unit) as [det _]. split.
  - destruct (mediant_children (d*y) x x y) as [l r]. unfold inside. rewrite l,r,det. lia.
  - intros p q. exact (neighbor_minimum _ _ _ _ p q hx hy det).
Qed.

Theorem pell_bracket_spectrum d x y q (unit : x^2-d*y^2=1) :
  (exists p, inside (d*y) x p q x y) <-> exists i j, 0<=i /\ 0<=j /\ q=x+y+x*i+y*j.
Proof. apply denominator_spectrum, (proj1 (pell_bracket_errors d x y unit)). Qed.

Theorem pell_bracket_refine d x y (hd : 0<d) (hx : 0<x) (hy : 0<y) (unit : x^2-d*y^2=1) :
  let X := x^2+d*y^2 in let Y := 2*x*y in
  X^2-d*Y^2=1 /\ inside (d*y) x (d*Y) X x y /\ inside (d*y) x X Y x y.
Proof. cbv zeta. destruct (pell_bracket_errors d x y unit) as [det _]. split.
  - replace ((x^2+d*y^2)^2-d*(2*x*y)^2) with ((x^2-d*y^2)^2) by ring. now rewrite unit.
  - split; apply (interval_parameterization _ _ _ _ _ _ det).
    + exists x,(d*y). repeat split; try assumption; try apply Z.mul_pos_pos; try assumption; ring.
    + exists y,x. repeat split; try assumption; ring.
Qed.

Fixpoint fundamental (p q : Z) (n : nat) : Z :=
  match n with O => 0 | S j => match j with O => 1 | S i =>
    p*fundamental p q j+q*fundamental p q i end end.

Theorem general_gap p q u v (hu : follows p q u) (hv : follows p q v) n r :
  u n*v (n+r)%nat-u (n+r)%nat*v n=fundamental p q r*det u v n.
Proof.
  set (D:=fun k : nat => u n*v (n+k)%nat-u (n+k)%nat*v n).
  assert (rec : forall k, D (S (S k))=p*D (S k)+q*D k).
  { intro k. unfold D. rewrite !Nat.add_succ_r, hu, hv. ring. }
  assert (pair : forall k, D k=fundamental p q k*det u v n /\ D (S k)=fundamental p q (S k)*det u v n).
  { intro k; induction k as [|k [a b]].
    - unfold D,det. rewrite Nat.add_0_r,Nat.add_1_r. cbn [fundamental]. split;ring.
    - split; [exact b|]. rewrite rec,a,b.
      change (p*(fundamental p q (S k)*det u v n)+q*(fundamental p q k*det u v n) = (p*fundamental p q (S k)+q*fundamental p q k)*det u v n). ring. }
  exact (proj1 (pair r)).
Qed.

Theorem shifted_minor p q u v (hu : follows p q u) (hv : follows p q v) n i j :
  u (i+n)%nat*v (n+j)%nat-u (i+n+j)%nat*v n =
    power (-q) n*fundamental p q j*(u i*v 1%nat-u (S i)*v 0%nat).
Proof.
  assert (shift : follows p q (fun k => u (i+k)%nat)).
  { intro k. rewrite !Nat.add_succ_r. apply hu. }
  pose proof (general_gap _ _ _ _ shift hv n j) as h.
  rewrite (det_initial _ _ _ _ shift hv),Nat.add_0_r,Nat.add_1_r,Nat.add_assoc in h. rewrite h. ring.
Qed.

Theorem recurrence_vajda p q u (hu : follows p q u) n i j :
  u (n+i)%nat*u (n+j)%nat-u n*u (n+i+j)%nat =
    power (-q) n*fundamental p q i*fundamental p q j*(u 1%nat^2-u 0%nat*u 2%nat).
Proof.
  assert (shift : follows p q (fun k => u (S k))) by (intro k;apply hu).
  pose proof (general_gap _ _ _ _ hu shift 0%nat i) as base. unfold det in base.
  change (u 0%nat*u (S i)-u i*u 1%nat=fundamental p q i*(u 0%nat*u 2%nat-u 1%nat*u 1%nat)) in base.
  pose proof (shifted_minor _ _ _ _ hu hu n i j) as h. rewrite (Nat.add_comm i n) in h.
  replace (u n*u (n+i+j)%nat) with (u (n+i+j)%nat*u n) by ring.
  rewrite h. replace (u i*u 1%nat-u (S i)*u 0%nat) with (-(u 0%nat*u (S i)-u i*u 1%nat)) by ring.
  rewrite base. ring.
Qed.

Theorem recurrence_catalan p q u (hu : follows p q u) n r :
  u (n+r)%nat^2-u n*u (n+2*r)%nat = power (-q) n*fundamental p q r^2*(u 1%nat^2-u 0%nat*u 2%nat).
Proof.
  replace (n+2*r)%nat with (n+r+r)%nat by lia.
  rewrite (Z.pow_2_r (u (n+r)%nat)),(recurrence_vajda p q u hu n r r). ring.
Qed.
