From Stdlib Require Import ZArith Psatz Znumtheory List.
Open Scope Z_scope.
Theorem norm_composition (a b c e d : Z) :
 (a*c+d*b*e)^2-d*(a*e+b*c)^2 = (a^2-d*b^2)*(c^2-d*e^2).
Proof. ring. Qed.
Theorem pell_compose (a b c e d : Z)
 (h1 : a^2-d*b^2=1) (h2 : c^2-d*e^2=1) :
 (a*c+d*b*e)^2-d*(a*e+b*c)^2 = 1.
Proof. rewrite norm_composition, h1, h2; reflexivity. Qed.
Theorem pell_next (a b : Z) (h : a^2-2*b^2=1) :
 (3*a+4*b)^2-2*(2*a+3*b)^2=1.
Proof. nia. Qed.
Theorem pell_example : 17^2-2*12^2=1.
Proof. reflexivity. Qed.

Fixpoint unit_power (d a b : Z) (n : nat) : Z * Z :=
  match n with
  | O => (1,0)
  | S k => let '(x,y) := unit_power d a b k in (x*a+d*y*b, x*b+y*a)
  end.

Theorem power_norm d a b n :
  fst (unit_power d a b n)^2-d*snd (unit_power d a b n)^2 = (a^2-d*b^2)^Z.of_nat n.
Proof.
  induction n as [|n ih]; [change (1^2-d*0^2=1); ring|].
  cbn [unit_power]. destruct (unit_power d a b n) as [x y]. cbn [fst snd] in *.
  rewrite norm_composition, ih, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Theorem power_positive d a b (hd : 0<=d) (ha : 1<=a) (hb : 1<=b) n :
  1 <= fst (unit_power d a b n) /\ 0 <= snd (unit_power d a b n).
Proof.
  induction n as [|n ih]; [cbn; lia|].
  cbn [unit_power]. destruct (unit_power d a b n) as [x y]. cbn [fst snd] in *.
  destruct ih. split; nia.
Qed.

Local Lemma height_step d a b (hd : 0<=d) (ha : 1<=a) (hb : 1<=b) n :
  snd (unit_power d a b n) < snd (unit_power d a b (S n)).
Proof.
  pose proof (power_positive d a b hd ha hb n) as pos.
  cbn [unit_power]. destruct (unit_power d a b n) as [x y]. cbn [fst snd] in *. nia.
Qed.

Theorem power_height_strict d a b (hd : 0<=d) (ha : 1<=a) (hb : 1<=b) m n :
  (m<n)%nat -> snd (unit_power d a b m) < snd (unit_power d a b n).
Proof.
  intro h. induction h; [apply height_step; assumption|].
  eapply Z.lt_trans; [eassumption|apply height_step; assumption].
Qed.

Theorem power_height_bound d a b (hd : 0<=d) (ha : 1<=a) (hb : 1<=b) n :
  Z.of_nat n <= snd (unit_power d a b n).
Proof.
  induction n as [|n ih]; [cbn; lia|].
  pose proof (height_step d a b hd ha hb n). lia.
Qed.

Theorem power_injective d a b (hd : 0<=d) (ha : 1<=a) (hb : 1<=b) m n :
  unit_power d a b m = unit_power d a b n -> m=n.
Proof.
  intro h. destruct (Nat.lt_trichotomy m n) as [lt|[eq|gt]]; [|exact eq|].
  - pose proof (power_height_strict d a b hd ha hb m n lt). rewrite h in H. lia.
  - pose proof (power_height_strict d a b hd ha hb n m gt). rewrite h in H. lia.
Qed.

Theorem pell_unbounded d a b (hd : 0<=d) (ha : 1<=a) (hb : 1<=b)
  (unit : a^2-d*b^2=1) (bound : nat) :
  exists x y : Z, 1<=x /\ Z.of_nat bound < y /\ x^2-d*y^2=1.
Proof.
  pose proof (power_positive d a b hd ha hb (S bound)) as pos.
  pose proof (power_height_bound d a b hd ha hb (S bound)) as size.
  pose proof (power_norm d a b (S bound)) as eqn. rewrite unit, Z.pow_1_l in eqn by lia.
  exists (fst (unit_power d a b (S bound))), (snd (unit_power d a b (S bound))). lia.
Qed.

Theorem pell_two_unbounded (bound : nat) :
  exists x y : Z, 1<=x /\ Z.of_nat bound < y /\ x^2-2*y^2=1.
Proof. apply (pell_unbounded 2 3 2); lia. Qed.

Theorem silver_descent x y (hx : 0<=x) (hy : 0<y)
  (unit : x^2-2*y^2=1 \/ x^2-2*y^2= -1) :
  0<=2*y-x /\ 0<=x-y /\ x-y<y /\ (2*y-x)^2-2*(x-y)^2= -(x^2-2*y^2).
Proof.
  assert (lo : y<=x).
  { destruct (Z_le_gt_dec y x); [assumption|].
    assert (0 < (y-x)*(y+x)) by (apply Z.mul_pos_pos; lia). destruct unit; nia. }
  assert (hi : x<2*y).
  { destruct (Z_lt_ge_dec x (2*y)); [assumption|].
    assert (0 <= (x-2*y)*(x+2*y)) by (apply Z.mul_nonneg_nonneg; lia). destruct unit; nia. }
  repeat split; try lia; ring.
Qed.

Local Lemma silver_exists k : forall x y, 0<=x -> 0<=y -> Z.to_nat y=k ->
  (x^2-2*y^2=1 \/ x^2-2*y^2= -1) -> exists n, unit_power 2 1 1 n = (x,y).
Proof.
  induction k using lt_wf_ind. intros x y hx hy height unit.
  destruct (Z.eq_dec y 0) as [eq|nz].
  - subst y. assert (x=1) by (destruct unit; nia). subst x. exists O. reflexivity.
  - destruct (silver_descent x y hx ltac:(lia) unit) as [hx' [hy' [smaller flip]]].
    assert (sign : (2*y-x)^2-2*(x-y)^2=1 \/ (2*y-x)^2-2*(x-y)^2= -1) by lia.
    destruct (H (Z.to_nat (x-y)) ltac:(lia) (2*y-x) (x-y) hx' hy' eq_refl sign) as [n hn].
    exists (S n). cbn [unit_power]. rewrite hn. f_equal; ring.
Qed.

Theorem silver_classification x y :
  (0<=x /\ 0<=y /\ (x^2-2*y^2=1 \/ x^2-2*y^2= -1)) <->
  exists! n, unit_power 2 1 1 n=(x,y).
Proof.
  split.
  - intros [hx [hy unit]]. destruct (silver_exists (Z.to_nat y) x y hx hy eq_refl unit) as [n hn].
    exists n; split; [exact hn|]. intros m hm. apply (power_injective 2 1 1); try lia. congruence.
  - intros [n [hn _]]. pose proof (power_positive 2 1 1 ltac:(lia) ltac:(lia) ltac:(lia) n) as pos.
    pose proof (power_norm 2 1 1 n) as eqn. rewrite hn in pos,eqn. cbn [fst snd] in pos,eqn.
    replace (1^2-2*1^2) with (-1) in eqn by reflexivity.
    assert (sign : (-1)^Z.of_nat n=1 \/ (-1)^Z.of_nat n= -1).
    { clear hn eqn pos. induction n as [|n ih]; [left; reflexivity|].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. destruct ih; lia. }
    lia.
Qed.

Theorem silver_even_power n : unit_power 2 1 1 (2*n)%nat = unit_power 2 3 2 n.
Proof.
  induction n as [|n ih]; [reflexivity|].
  replace (2*S n)%nat with (S (S (2*n))) by lia.
  cbn [unit_power]. rewrite ih. destruct (unit_power 2 3 2 n). f_equal; ring.
Qed.

Theorem silver_odd_norm k :
  fst (unit_power 2 1 1 (S (2*k)))^2-2*snd (unit_power 2 1 1 (S (2*k)))^2= -1.
Proof.
  pose proof (power_norm 2 3 2 k) as unit.
  replace (3^2-2*2^2) with 1 in unit by reflexivity.
  rewrite Z.pow_1_l in unit by lia.
  cbn [unit_power]. rewrite silver_even_power. destruct (unit_power 2 3 2 k).
  cbn [fst snd] in *. rewrite norm_composition, unit. reflexivity.
Qed.

Theorem pell_two_classification x y :
  (0<=x /\ 0<=y /\ x^2-2*y^2=1) <-> exists! k, unit_power 2 3 2 k=(x,y).
Proof.
  split.
  - intros [hx [hy unit]]. assert (hit : 0<=x /\ 0<=y /\ (x^2-2*y^2=1 \/ x^2-2*y^2= -1)) by tauto.
    apply silver_classification in hit. destruct hit as [n [hn _]].
    set (k := (n/2)%nat). assert (cases : n=(2*k)%nat \/ n=S (2*k)).
    { unfold k. pose proof (Nat.div_mod n 2 ltac:(lia)). pose proof (Nat.mod_upper_bound n 2 ltac:(lia)). lia. }
    destruct cases as [even|odd].
    + rewrite even, silver_even_power in hn. exists k; split; [exact hn|].
      intros j hj. apply (power_injective 2 3 2); try lia. congruence.
    + pose proof (silver_odd_norm k) as neg. rewrite <- odd, hn in neg. cbn [fst snd] in neg. lia.
  - intros [n [hn _]]. pose proof (power_positive 2 3 2 ltac:(lia) ltac:(lia) ltac:(lia) n) as pos.
    pose proof (power_norm 2 3 2 n) as eqn. rewrite hn in pos,eqn. cbn [fst snd] in pos,eqn.
    replace (3^2-2*2^2) with 1 in eqn by reflexivity. rewrite Z.pow_1_l in eqn by lia. lia.
Qed.

Local Lemma square_abs z : (Z.abs z)^2 = z^2.
Proof. destruct (Z.abs_spec z) as [[_ h]|[_ h]]; rewrite h; ring. Qed.

Theorem pell_two_signed x y :
  x^2-2*y^2=1 <-> exists! k, unit_power 2 3 2 k=(Z.abs x,Z.abs y).
Proof.
  rewrite <- pell_two_classification, !square_abs.
  pose proof (Z.abs_nonneg x). pose proof (Z.abs_nonneg y). tauto.
Qed.

Theorem pell_two_negative x y :
  x^2-2*y^2= -1 <-> exists! k, unit_power 2 1 1 (S (2*k))=(Z.abs x,Z.abs y).
Proof.
  split.
  - intro unit. assert (sign : (Z.abs x)^2-2*(Z.abs y)^2= -1) by now rewrite !square_abs.
    destruct (silver_exists (Z.to_nat (Z.abs y)) _ _ (Z.abs_nonneg x) (Z.abs_nonneg y)
      eq_refl (or_intror sign)) as [n hn].
    set (k := (n/2)%nat). assert (cases : n=(2*k)%nat \/ n=S (2*k)).
    { unfold k. pose proof (Nat.div_mod n 2 ltac:(lia)). pose proof (Nat.mod_upper_bound n 2 ltac:(lia)). lia. }
    destruct cases as [even|odd].
    + rewrite even, silver_even_power in hn. pose proof (power_norm 2 3 2 k) as pos.
      rewrite hn in pos. cbn [fst snd] in pos. replace (3^2-2*2^2) with 1 in pos by reflexivity.
      rewrite Z.pow_1_l in pos by lia. lia.
    + rewrite odd in hn. exists k; split; [exact hn|]. intros j hj.
      assert (eqn : S (2*k)=S (2*j)).
      { apply (power_injective 2 1 1); try lia. congruence. } lia.
  - intros [k [hk _]]. pose proof (silver_odd_norm k) as neg. rewrite hk in neg.
    cbn [fst snd] in neg. now rewrite !square_abs in neg.
Qed.

Definition near_power t := unit_power (t^2+1) t 1.
Theorem near_norm t n : fst (near_power t n)^2-(t^2+1)*snd (near_power t n)^2=(-1)^Z.of_nat n.
Proof. unfold near_power. rewrite power_norm. replace (t^2-(t^2+1)*1^2) with (-1) by ring. reflexivity. Qed.
Theorem near_descent t x y (ht : 1<=t) (hx : 0<=x) (hy : 0<y) (h : Z.abs (x^2-(t^2+1)*y^2)=1) :
  let v:=x-t*y in 0<=v /\ 2*t*v<=y /\ v<y /\ 0<=y-t*v /\
    (y-t*v)^2-(t^2+1)*v^2= -(x^2-(t^2+1)*y^2).
Proof.
  set (v:=x-t*y). assert (norm : -1<=x^2-(t^2+1)*y^2<=1) by lia.
  assert (lo : 0<=v).
  { destruct (Z_le_gt_dec 0 v); [assumption|]. unfold v in g.
    assert (gap : 0<(t*y-x)*(t*y+x)) by (apply Z.mul_pos_pos;nia).
    nia. }
  assert (eq : v^2+y*(2*t*v-y)=x^2-(t^2+1)*y^2) by (unfold v;ring).
  assert (half : 2*t*v<=y).
  { destruct (Z_le_gt_dec (2*t*v) y); [assumption|].
    assert (0<y*(2*t*v-y)) by (apply Z.mul_pos_pos;lia).
    assert (v<>0) by (intro z;rewrite z in g;nia). nia. }
  repeat split; nia.
Qed.

Local Lemma near_exists t (ht : 1<=t) k : forall x y, 0<=x -> 0<=y -> Z.to_nat y=k ->
  Z.abs (x^2-(t^2+1)*y^2)=1 -> exists n, near_power t n=(x,y).
Proof.
  induction k using lt_wf_ind. intros x y hx hy height h.
  destruct (Z.eq_dec y 0) as [z|nz].
  - subst y. assert (x=1) by nia. subst x. exists O. reflexivity.
  - set (v:=x-t*y).
    destruct (near_descent t x y ht hx ltac:(lia) h) as [lo [half [small [pos flip]]]].
    fold v in lo,half,small,pos,flip.
    assert (sign : Z.abs ((y-t*v)^2-(t^2+1)*v^2)=1) by now rewrite flip,Z.abs_opp.
    destruct (H (Z.to_nat v) ltac:(lia) (y-t*v) v pos lo eq_refl sign) as [n hn].
    exists (S n). unfold near_power in *. cbn [unit_power]. rewrite hn. unfold v. f_equal;ring.
Qed.
Theorem near_classification t x y (ht : 1<=t) :
  Z.abs (x^2-(t^2+1)*y^2)=1 <-> exists! n, near_power t n=(Z.abs x,Z.abs y).
Proof.
  split.
  - intro h. destruct (near_exists t ht (Z.to_nat (Z.abs y)) _ _ (Z.abs_nonneg x) (Z.abs_nonneg y)
      eq_refl ltac:(now rewrite !square_abs)) as [n hn].
    exists n. split; [exact hn|]. intros j hj. apply (power_injective (t^2+1) t 1); try nia. fold (near_power t). congruence.
  - intros [n [hn _]]. pose proof (near_norm t n) as eqn. rewrite hn in eqn. cbn [fst snd] in eqn.
    rewrite !square_abs in eqn. rewrite eqn,Z.abs_pow. apply Z.pow_1_l. lia.
Qed.
Theorem near_even_power t k : near_power t (2*k)%nat = unit_power (t^2+1) (2*t^2+1) (2*t) k.
Proof. induction k as [|k ih]; [reflexivity|].
  replace (2*S k)%nat with (S(S(2*k))) by lia. unfold near_power in *. cbn [unit_power].
  rewrite ih. destruct (unit_power (t^2+1) (2*t^2+1) (2*t) k). f_equal; ring.
Qed.
Local Lemma near_sign t k p : fst (near_power t (2*k+p)%nat)^2-
  (t^2+1)*snd (near_power t (2*k+p)%nat)^2=(-1)^Z.of_nat p.
Proof. rewrite near_norm,Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r,Z.pow_mul_r by lia.
  change (1^Z.of_nat k*(-1)^Z.of_nat p=(-1)^Z.of_nat p). rewrite Z.pow_1_l by lia. ring.
Qed.
Theorem near_parity t x y (ht : 1<=t) p (hp : (p<2)%nat) :
  x^2-(t^2+1)*y^2=(-1)^Z.of_nat p <->
  exists! k, near_power t (2*k+p)%nat=(Z.abs x,Z.abs y).
Proof.
  split.
  - intro h. assert (unit : Z.abs (x^2-(t^2+1)*y^2)=1).
    { rewrite h,Z.abs_pow. apply Z.pow_1_l. lia. }
    apply (near_classification t x y ht) in unit. destruct unit as [n [hn _]].
    set (k:=(n/2)%nat). set (r:=(n mod 2)%nat).
    assert (parts : n=(2*k+r)%nat) by (unfold k,r;apply Nat.div_mod;lia).
    assert (hr : (r<2)%nat) by (unfold r;apply Nat.mod_upper_bound;lia).
    pose proof (near_sign t k r) as sign. rewrite <- parts,hn in sign. cbn [fst snd] in sign.
    rewrite !square_abs in sign. assert (r=p).
    { destruct p as [|[|p]],r as [|[|r]]; try lia; cbn in h,sign;lia. }
    subst r. assert (idx : n=(2*k+p)%nat) by lia.
    exists k. split; [now rewrite <-idx|]. intros j hj. assert ((2*k+p)%nat=(2*j+p)%nat).
    { apply (power_injective (t^2+1) t 1); try nia. fold (near_power t). now rewrite <- idx,hn,hj. } lia.
  - intros [k [hk _]]. pose proof (near_sign t k p) as sign.
    rewrite hk in sign. cbn [fst snd] in sign. now rewrite !square_abs in sign.
Qed.
Theorem near_positive t x y (ht : 1<=t) :
  x^2-(t^2+1)*y^2=1 <-> exists! k, unit_power (t^2+1) (2*t^2+1) (2*t) k=(Z.abs x,Z.abs y).
Proof. pose proof (near_parity t x y ht O ltac:(lia)) as eqn.
  change ((x^2-(t^2+1)*y^2=1) <-> exists! k, near_power t (2*k+0)%nat=(Z.abs x,Z.abs y)) in eqn.
  split;intro h.
  - apply eqn in h. destruct h as [k [hk uq]]. exists k. split.
    + now rewrite Nat.add_0_r,near_even_power in hk.
    + intros j hj. apply uq. now rewrite Nat.add_0_r,near_even_power.
  - apply eqn. destruct h as [k [hk uq]]. exists k. split.
    + now rewrite Nat.add_0_r,near_even_power.
    + intros j hj. apply uq. now rewrite Nat.add_0_r,near_even_power in hj.
Qed.

Theorem near_recurrence t n : near_power t (S(S n))=
  (2*t*fst (near_power t (S n))+fst (near_power t n),
   2*t*snd (near_power t (S n))+snd (near_power t n)).
Proof. unfold near_power. cbn [unit_power]. destruct (unit_power (t^2+1) t 1 n).
  cbn [fst snd]. f_equal; ring. Qed.
Theorem near_growth t (ht : 1<=t) n : (2*t)^Z.of_nat n <= snd (near_power t (S n)).
Proof. induction n as [|n ih]; [reflexivity|].
  rewrite near_recurrence,Nat2Z.inj_succ,Z.pow_succ_r by lia. cbn [snd].
  pose proof (power_positive (t^2+1) t 1 ltac:(nia) ht ltac:(lia) n) as pos.
  fold (near_power t) in pos. destruct pos. apply Z.le_trans with (2*t*snd (near_power t (S n))); [|lia].
  replace ((2*t)^Z.of_nat n*(2*t)) with (2*t*(2*t)^Z.of_nat n) by ring.
  apply Z.mul_le_mono_nonneg_l; lia.
Qed.
Definition near_back t (z : Z*Z) := let v:=fst z-t*snd z in (snd z-t*v,v).
Theorem near_previous t n : near_back t (near_power t (S n))=near_power t n.
Proof. unfold near_back,near_power. cbn [unit_power]. destruct (unit_power (t^2+1) t 1 n).
  cbn [fst snd]. f_equal;ring. Qed.
Fixpoint near_steps t (fuel : nat) (z : Z*Z) : nat :=
  match fuel with O => O | S f => if snd z=?0 then O else S (near_steps t f (near_back t z)) end.
Theorem near_steps_power t (ht : 1<=t) n fuel : (n<=fuel)%nat -> near_steps t fuel (near_power t n)=n.
Proof. revert fuel. induction n as [|n ih]; intros [|f] enough; try reflexivity; [lia|].
  pose proof (power_height_bound (t^2+1) t 1 ltac:(nia) ht ltac:(lia) (S n)) as bound.
  fold (near_power t) in bound. assert (nz : (snd (near_power t (S n))=?0)=false) by (apply Z.eqb_neq; lia).
  cbn [near_steps]. rewrite nz,near_previous,ih by lia. reflexivity.
Qed.
Definition near_index t x y := near_steps t (Z.to_nat (Z.abs y)) (Z.abs x,Z.abs y).
Theorem near_index_exact t x y (ht : 1<=t) n : near_power t n=(Z.abs x,Z.abs y) -> near_index t x y=n.
Proof. intro h. pose proof (power_height_bound (t^2+1) t 1 ltac:(nia) ht ltac:(lia) n) as bound.
  fold (near_power t) in bound. rewrite h in bound. cbn [snd] in bound.
  unfold near_index. rewrite <-h. apply near_steps_power;lia.
Qed.
Theorem near_index_spec t x y (ht : 1<=t) :
  near_power t (near_index t x y)=(Z.abs x,Z.abs y) <-> Z.abs (x^2-(t^2+1)*y^2)=1.
Proof. split.
  - intro hn. pose proof (near_norm t (near_index t x y)) as eqn. rewrite hn in eqn. cbn [fst snd] in eqn.
    rewrite !square_abs in eqn. rewrite eqn,Z.abs_pow. apply Z.pow_1_l;lia.
  - intro h. apply (near_classification t x y ht) in h. destruct h as [n [hn _]].
    now rewrite (near_index_exact t x y ht n hn).
Qed.
Theorem near_ten_example : near_index 3 (-117) 37=3%nat /\ near_power 3 3=(117,37).
Proof. split;reflexivity. Qed.

Definition below_power t := unit_power (t^2-1) t 1.
Theorem below_norm t n : fst (below_power t n)^2-(t^2-1)*snd (below_power t n)^2=1.
Proof. unfold below_power. rewrite power_norm. replace (t^2-(t^2-1)*1^2) with 1 by ring.
  apply Z.pow_1_l;lia. Qed.
Theorem below_descent t x y (ht : 2<=t) (hx : 0<=x) (hy : 0<y) (h : Z.abs (x^2-(t^2-1)*y^2)=1) :
  let v:=t*y-x in 0<=v /\ v<y /\ (2*t-1)*v<=y /\ 0<=y-t*v /\
    (y-t*v)^2-(t^2-1)*v^2=x^2-(t^2-1)*y^2.
Proof. set (v:=t*y-x).
  assert (unit : -1<=x^2-(t^2-1)*y^2<=1) by lia.
  assert (lo : 0<=v).
  { destruct (Z_le_gt_dec 0 v); [assumption|]. unfold v in g.
    assert (0<(x-t*y)*(x+t*y)) by (apply Z.mul_pos_pos;nia). nia. }
  assert (small : v<y).
  { destruct (Z_lt_ge_dec v y); [assumption|]. unfold v in g.
    assert (0<=((t-1)*y-x)*((t-1)*y+x)) by (apply Z.mul_nonneg_nonneg;nia).
    assert (0<=(t-2)*(y*y)) by (apply Z.mul_nonneg_nonneg;nia). nia. }
  assert (eq : v^2-y*(2*t*v-y)=x^2-(t^2-1)*y^2) by (unfold v;ring).
  assert (shrink : (2*t-1)*v<=y).
  { destruct (Z_le_gt_dec ((2*t-1)*v) y); [assumption|].
    assert (v<>0) by (intro z;rewrite z in g;nia).
    assert (0<=y*(2*t*v-y-v-1)) by (apply Z.mul_nonneg_nonneg;nia).
    assert (0<=v*(y-v-1)) by (apply Z.mul_nonneg_nonneg;lia). nia. }
  repeat split; nia.
Qed.
Local Lemma below_exists t (ht : 2<=t) k : forall x y, 0<=x -> 0<=y -> Z.to_nat y=k ->
  Z.abs (x^2-(t^2-1)*y^2)=1 -> exists n, below_power t n=(x,y).
Proof.
  induction k using lt_wf_ind. intros x y hx hy height h. destruct (Z.eq_dec y 0) as [z|nz].
  - subst y. assert (x=1) by nia. subst x. exists O. reflexivity.
  - set (v:=t*y-x).
    destruct (below_descent t x y ht hx ltac:(lia) h) as [lo [small [shrink [pos same]]]].
    fold v in lo,small,shrink,pos,same.
    assert (sign : Z.abs ((y-t*v)^2-(t^2-1)*v^2)=1) by now rewrite same.
    destruct (H (Z.to_nat v) ltac:(lia) (y-t*v) v pos lo eq_refl sign) as [n hn].
    exists (S n). unfold below_power in *. cbn [unit_power]. rewrite hn. unfold v. f_equal;ring.
Qed.
Theorem below_classification t x y (ht : 2<=t) :
  x^2-(t^2-1)*y^2=1 <-> exists! n, below_power t n=(Z.abs x,Z.abs y).
Proof. split.
  - intro h. destruct (below_exists t ht (Z.to_nat (Z.abs y)) _ _ (Z.abs_nonneg x) (Z.abs_nonneg y)
      eq_refl ltac:(now rewrite !square_abs,h)) as [n hn].
    exists n. split; [exact hn|]. intros j hj. apply (power_injective (t^2-1) t 1); try nia. fold (below_power t). congruence.
  - intros [n [hn _]]. pose proof (below_norm t n) as norm. rewrite hn in norm.
    cbn [fst snd] in norm. now rewrite !square_abs in norm.
Qed.
Theorem below_negative_impossible t x y (ht : 2<=t) : x^2-(t^2-1)*y^2<> -1.
Proof. intro h. destruct (below_exists t ht (Z.to_nat (Z.abs y)) _ _ (Z.abs_nonneg x) (Z.abs_nonneg y)
    eq_refl ltac:(now rewrite !square_abs,h)) as [n hn].
  pose proof (below_norm t n) as norm. rewrite hn in norm. cbn [fst snd] in norm.
  rewrite !square_abs,h in norm. discriminate.
Qed.
Theorem below_recurrence t n : below_power t (S(S n))=
  (2*t*fst (below_power t (S n))-fst (below_power t n),
   2*t*snd (below_power t (S n))-snd (below_power t n)).
Proof. unfold below_power. cbn [unit_power]. destruct (unit_power (t^2-1) t 1 n).
  cbn [fst snd]. f_equal;ring. Qed.

Definition scale_y s (z : Z*Z) := (fst z,s*snd z).
Theorem power_scale d s a b n : scale_y s (unit_power (d*s^2) a b n)=unit_power d a (s*b) n.
Proof. induction n as [|n ih]; [unfold scale_y;cbn;f_equal;ring|].
  cbn [unit_power]. rewrite <-ih. destruct (unit_power (d*s^2) a b n).
  unfold scale_y; cbn [fst snd]. f_equal;ring.
Qed.
Theorem below_lift t k : near_power t (2*k)%nat=scale_y (2*t) (below_power (2*t^2+1) k).
Proof. unfold below_power. replace ((2*t^2+1)^2-1) with ((t^2+1)*(2*t)^2) by ring.
  now rewrite power_scale,near_even_power,Z.mul_1_r.
Qed.
Theorem near_height_multiple t x y (ht : 1<=t) : x^2-(t^2+1)*y^2=1 -> (2*t | y).
Proof. intro h. destruct (proj1 (near_parity t x y ht O ltac:(lia)) h) as [k [hk _]].
  rewrite Nat.add_0_r,below_lift in hk. pose proof (f_equal (@snd Z Z) hk) as eqn.
  unfold scale_y in eqn. cbn [snd] in eqn. destruct (Z.abs_spec y) as [[_ pos]|[_ neg]].
  - exists (snd (below_power (2*t^2+1) k)). nia.
  - exists (-snd (below_power (2*t^2+1) k)). nia.
Qed.
Theorem near_below_correspondence t x y (ht : 1<=t) : x^2-(t^2+1)*y^2=1 <->
  exists! z, y=(2*t)*z /\ x^2-((2*t^2+1)^2-1)*z^2=1.
Proof. split.
  - intro h. destruct (near_height_multiple t x y ht h) as [z hz]. exists z. split.
    + split; [nia|rewrite hz in h;nia].
    + intros w [hw _]. apply (Z.mul_reg_l _ _ (2*t)); nia.
  - intros [z [[-> h] _]]. nia.
Qed.
Theorem below_fifteen_example : below_power 4 3=(244,63) /\ 244^2-15*63^2=1.
Proof. split;reflexivity. Qed.

Fixpoint cheb_rec (t u v : Z) (n : nat) : Z :=
  match n with
  | O => u
  | S k => match k with
           | O => v
           | S j => 2*t*cheb_rec t u v k-cheb_rec t u v j
           end
  end.
Definition cheb_t t := cheb_rec t 1 t.
Definition cheb_s t := cheb_rec t 0 1.

Theorem below_chebyshev t n : below_power t n=(cheb_t t n,cheb_s t n).
Proof.
  assert (pair : forall k, below_power t k=(cheb_t t k,cheb_s t k) /\
    below_power t (S k)=(cheb_t t (S k),cheb_s t (S k))).
  { induction k as [|k [h j]].
    - split; [reflexivity|]. unfold below_power,cheb_t,cheb_s. cbn [unit_power cheb_rec].
      f_equal;ring.
    - split; [exact j|]. rewrite below_recurrence,h,j. reflexivity. }
  exact (proj1 (pair n)).
Qed.

Theorem pell_chebyshev_coordinates d a b (norm : a^2-d*b^2=1) n :
  unit_power d a b n=(cheb_t a n,b*cheb_s a n).
Proof.
  pose proof (power_scale d b a 1 n) as eq. rewrite Z.mul_1_r in eq.
  replace (d*b^2) with (a^2-1) in eq by lia. fold (below_power a n) in eq.
  rewrite below_chebyshev in eq. exact (eq_sym eq).
Qed.

Theorem chebyshev_pell_identity t n : (cheb_t t n)^2-(t^2-1)*(cheb_s t n)^2=1.
Proof. pose proof (below_norm t n) as h. rewrite below_chebyshev in h. exact h. Qed.

Theorem chebyshev_pell_classification t x y (ht : 2<=t) :
  x^2-(t^2-1)*y^2=1 <-> exists! n, (cheb_t t n,cheb_s t n)=(Z.abs x,Z.abs y).
Proof.
  rewrite (below_classification t x y ht). unfold unique. setoid_rewrite below_chebyshev. reflexivity.
Qed.

Theorem near_even_chebyshev t k :
  near_power t (2*k)%nat=(cheb_t (2*t^2+1) k,2*t*cheb_s (2*t^2+1) k).
Proof. rewrite below_lift,below_chebyshev. reflexivity. Qed.

Theorem pell_power_add d a b m n :
  unit_power d a b (m+n) =
    (fst (unit_power d a b m)*fst (unit_power d a b n)+d*snd (unit_power d a b m)*snd (unit_power d a b n),
     fst (unit_power d a b m)*snd (unit_power d a b n)+snd (unit_power d a b m)*fst (unit_power d a b n)).
Proof.
  induction n as [|n ih].
  - rewrite Nat.add_0_r. destruct (unit_power d a b m). cbn [fst snd unit_power]. f_equal;ring.
  - rewrite Nat.add_succ_r. cbn [unit_power]. rewrite ih.
    destruct (unit_power d a b m), (unit_power d a b n). cbn [fst snd]. f_equal;ring.
Qed.

Theorem pell_power_multiply_index d a b m n :
  unit_power d a b (m*n)=unit_power d (fst (unit_power d a b m)) (snd (unit_power d a b m)) n.
Proof.
  induction n as [|n ih]; [now rewrite Nat.mul_0_r|].
  rewrite Nat.mul_succ_r,pell_power_add,ih. cbn [unit_power].
  destruct (unit_power d (fst (unit_power d a b m)) (snd (unit_power d a b m)) n).
  reflexivity.
Qed.

Theorem chebyshev_composition t m n :
  cheb_t t (m*n)=cheb_t (cheb_t t m) n /\ cheb_s t (m*n)=cheb_s t m*cheb_s (cheb_t t m) n.
Proof.
  pose proof (pell_power_multiply_index (t^2-1) t 1 m n) as h.
  fold (below_power t (m*n)%nat) (below_power t m) in h. rewrite !below_chebyshev in h.
  cbn [fst snd] in h. rewrite pell_chebyshev_coordinates in h by apply chebyshev_pell_identity.
  now injection h.
Qed.

Theorem chebyshev_triple_factor t n :
  (cheb_t t (n*3))^2-1=((cheb_t t n)^2-1)*(4*(cheb_t t n)^2-1)^2.
Proof. rewrite (proj1 (chebyshev_composition t n 3)). unfold cheb_t at 1. cbn [cheb_rec]. ring. Qed.

Theorem chebyshev_index_eighteen :
  cheb_t 7 9=cheb_t 2 18 /\ forall n, below_power 2 n=(9863382151,5694626340) <-> n=18%nat.
Proof.
  split; [reflexivity|]. intro n. change (9863382151,5694626340) with (below_power 2 18).
  split; [apply (power_injective 3 2 1); lia|intros ->; reflexivity].
Qed.

Theorem pell_33_fundamental :
  23^2-33*4^2=1 /\ forall x y:Z, 0<=x -> 0<y -> x^2-33*y^2=1 -> 4<=y.
Proof.
  split; [reflexivity|]. intros x y hx hy eq.
  destruct (Z_lt_ge_dec y 4); [|lia]. assert (y=1 \/ y=2 \/ y=3) by lia.
  destruct H as [eqy|[eqy|eqy]]; subst y; first [destruct (Z_le_gt_dec x 5); nia |
    destruct (Z_le_gt_dec x 11); nia | destruct (Z_le_gt_dec x 17); nia].
Qed.

Theorem smooth_index_nine_witness :
  cheb_t 23 9=2*229568340458699+1 /\ forall n,
    unit_power 33 23 4 n=(459136680917399,79925437177380) <-> n=9%nat.
Proof.
  split; [reflexivity|]. intro n. change (459136680917399,79925437177380) with (unit_power 33 23 4 9).
  split; [apply power_injective; lia|intros ->; reflexivity].
Qed.

Theorem smooth_index_nine_factorization :
  229568340458699*229568340458700=2^2*3^7*5^2*11*37^4*47^2*71^2*179^2*181^2.
Proof. reflexivity. Qed.

Theorem smooth_index_nine_prime_bound :
  prime 181 /\ (181 | 229568340458699*229568340458700) /\
  forall p, prime p -> (p | 229568340458699*229568340458700) -> p<=181.
Proof.
  assert (pr : prime 181).
  { apply prime_alt. split; [lia|]. intros z hz div.
    assert (cert : forallb (fun i => negb (Z.eqb (181 mod Z.of_nat i) 0)) (seq 2 179)=true)
      by (vm_compute; reflexivity).
    rewrite forallb_forall in cert. specialize (cert (Z.to_nat z) ltac:(apply in_seq; lia)).
    rewrite Z2Nat.id in cert by lia. apply Z.mod_divide in div; [rewrite div in cert; discriminate|lia]. }
  split; [exact pr|]. split; [apply Z.mod_divide; [lia|reflexivity]|].
  intros p hp hit. rewrite smooth_index_nine_factorization in hit.
  assert (pow : forall a (k:nat), (p | a^(Z.of_nat k)) -> (p | a)).
  { intros a k. induction k as [|k ih].
    - intro unit. change (p | 1) in unit.
      pose proof (Z.divide_pos_le p 1 ltac:(lia) unit). pose proof (prime_ge_2 _ hp). lia.
    - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. intro div.
      destruct (prime_mult _ hp _ _ div); auto. }
  assert (bound : forall q, 0<q -> q<=181 -> (p | q) -> p<=181).
  { intros q hq le d. pose proof (Z.divide_pos_le p q hq d). lia. }
  repeat match goal with
  | h : (p | _ * _) |- _ => apply (prime_mult _ hp) in h; destruct h as [h|h]
  end;
  first [lazymatch type of hit with (p | ?a ^ ?k) =>
    pose proof (pow a (Z.to_nat k) hit) as base; exact (bound a ltac:(lia) ltac:(lia) base) end |
    eapply bound; [| |exact hit]; lia].
Qed.

Fixpoint consecutive_power (c : Z) (n : nat) : Z*Z :=
  match n with
  | O => (0,0)
  | S k => let '(u,v) := consecutive_power c k in
      ((2*c+1)*u+2*c*(c+1)*v+c,2*u+1+(2*c+1)*v)
  end.

Theorem consecutive_product_coordinates c n :
  (2*fst(consecutive_power c n)+1,snd(consecutive_power c n)) =
  (cheb_t (2*c+1) n,cheb_s (2*c+1) n).
Proof.
  rewrite <- below_chebyshev. unfold below_power. induction n as [|n ih]; [reflexivity|].
  cbn [consecutive_power unit_power]. rewrite <- ih.
  destruct (consecutive_power c n) as [u v]. cbn [fst snd]. f_equal;ring.
Qed.

Theorem consecutive_product_norm c n :
  fst(consecutive_power c n)*(fst(consecutive_power c n)+1)=c*(c+1)*snd(consecutive_power c n)^2.
Proof.
  pose proof (consecutive_product_coordinates c n) as eq. pose proof (f_equal (@fst Z Z) eq) as x. pose proof (f_equal (@snd Z Z) eq) as y. cbn [fst snd] in x,y.
  pose proof (chebyshev_pell_identity (2*c+1) n) as h. rewrite <- x,<- y in h. nia.
Qed.

Theorem consecutive_product_classification c u v (hc : 1<=c) (hu : 0<=u) (hv : 0<=v) :
  u*(u+1)=c*(c+1)*v^2 <-> exists! n, consecutive_power c n=(u,v).
Proof.
  pose proof (chebyshev_pell_classification (2*c+1) (2*u+1) v ltac:(lia)) as h.
  rewrite !Z.abs_eq in h by lia.
  assert (equiv : forall n, (cheb_t (2*c+1) n,cheb_s (2*c+1) n)=(2*u+1,v) <-> consecutive_power c n=(u,v)).
  { intro n. rewrite <- consecutive_product_coordinates. destruct (consecutive_power c n) as [x y].
    cbn [fst snd]. split; intro e.
    - pose proof (f_equal (@fst Z Z) e) as h1. pose proof (f_equal (@snd Z Z) e) as h2.
      cbn [fst snd] in h1,h2. f_equal;lia.
    - now inversion e. }
  unfold unique in h |- *. setoid_rewrite equiv in h. rewrite <- h. split;intro e;nia.
Qed.

Theorem consecutive_product_composition c m n :
  consecutive_power c (m*n) =
    (fst(consecutive_power (fst(consecutive_power c m)) n),
     snd(consecutive_power c m)*snd(consecutive_power (fst(consecutive_power c m)) n)).
Proof.
  pose proof (consecutive_product_coordinates c m) as a. pose proof (f_equal (@fst Z Z) a) as xm. pose proof (f_equal (@snd Z Z) a) as ym. cbn [fst snd] in xm,ym.
  pose proof (consecutive_product_coordinates (fst(consecutive_power c m)) n) as b. pose proof (f_equal (@fst Z Z) b) as xn. pose proof (f_equal (@snd Z Z) b) as yn. cbn [fst snd] in xn,yn.
  pose proof (consecutive_product_coordinates c (m*n)%nat) as e. pose proof (f_equal (@fst Z Z) e) as xmn. pose proof (f_equal (@snd Z Z) e) as ymn. cbn [fst snd] in xmn,ymn.
  destruct (chebyshev_composition (2*c+1) m n) as [tx sy].
  rewrite <- xm,<- xn,<- xmn in tx. rewrite <- xm,<- ym,<- yn,<- ymn in sy.
  destruct (consecutive_power c (m*n)%nat); cbn [fst snd] in *. f_equal;lia.
Qed.

Theorem consecutive_product_index_bound c (hc : 1<=c) n :
  c*Z.of_nat n <= fst(consecutive_power c n) /\ Z.of_nat n <= snd(consecutive_power c n).
Proof.
  induction n as [|n [hu hv]]; [cbn;lia|].
  cbn [consecutive_power]. destruct (consecutive_power c n) as [u v].
  cbn [fst snd] in *. rewrite Nat2Z.inj_succ.
  pose proof (Nat2Z.is_nonneg n). assert (0<=u) by nia. assert (0<=v) by lia. split;nia.
Qed.

Theorem consecutive_product_square_quotient c m n :
  let u:=fst(consecutive_power c m) in let w:=fst(consecutive_power c (m*n)%nat) in
  w*(w+1)=u*(u+1)*snd(consecutive_power u n)^2.
Proof. cbv zeta. rewrite consecutive_product_composition. apply consecutive_product_norm. Qed.

Theorem consecutive_product_cone c (hc:1<=c) n :
  c*snd(consecutive_power c n)<=fst(consecutive_power c n) /\
  fst(consecutive_power c n)<=(c+1)*snd(consecutive_power c n).
Proof.
  induction n as [|n [lo hi]]; [cbn;lia|].
  cbn [consecutive_power]. destruct (consecutive_power c n) as [u v].
  cbn [fst snd] in *. assert (0<=v) by nia. assert (0<=c*v) by nia. split;nia.
Qed.

Theorem consecutive_product_growth_step c (hc:1<=c) n :
  (4*c+1)*(4*fst(consecutive_power c n)+1)<=4*fst(consecutive_power c (S n))+1 /\
  4*fst(consecutive_power c (S n))+1<=(4*c+3)*(4*fst(consecutive_power c n)+1).
Proof.
  destruct (consecutive_product_cone c hc n) as [lo hi].
  cbn [consecutive_power]. destruct (consecutive_power c n) as [u v]. cbn [fst snd] in *.
  assert (0<=c*((c+1)*v-u)) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=(c+1)*(u-c*v)) by (apply Z.mul_nonneg_nonneg;lia). split;nia.
Qed.

Theorem consecutive_product_height_window c (hc:1<=c) n :
  (4*c+1)^Z.of_nat n<=4*fst(consecutive_power c n)+1 /\
  4*fst(consecutive_power c n)+1<=(4*c+3)^Z.of_nat n.
Proof.
  induction n as [|n [lo hi]]; [cbn;lia|].
  destruct (consecutive_product_growth_step c hc n) as [a b].
  rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia. split.
  - eapply Z.le_trans; [apply Z.mul_le_mono_nonneg_l; [lia|exact lo]|exact a].
  - eapply Z.le_trans; [exact b|apply Z.mul_le_mono_nonneg_l; [lia|exact hi]].
Qed.

Theorem consecutive_product_support (P:Z->Prop) (mul:forall x y, P (x*y) <-> P x /\ P y) c n :
  (P (fst(consecutive_power c n)) /\ P (fst(consecutive_power c n)+1)) <->
  P c /\ P (c+1) /\ P (snd(consecutive_power c n)).
Proof.
  rewrite <-mul, consecutive_product_norm.
  replace (snd(consecutive_power c n)^2) with (snd(consecutive_power c n)*snd(consecutive_power c n)) by ring.
  rewrite !mul. tauto.
Qed.

Theorem consecutive_product_support_multiple (P:Z->Prop) (mul:forall x y, P (x*y) <-> P x /\ P y) c m n :
  (P (fst(consecutive_power c (m*n)%nat)) /\ P (fst(consecutive_power c (m*n)%nat)+1)) ->
  P (fst(consecutive_power c m)) /\ P (fst(consecutive_power c m)+1).
Proof.
  rewrite <-mul. pose proof (consecutive_product_square_quotient c m n) as q.
  cbv zeta in q. rewrite q, mul. intros [h _]. now apply mul.
Qed.

Definition consecutive_join c (p q : Z*Z) :=
  (fst p + fst q + 2*fst p*fst q + 2*c*(c+1)*snd p*snd q,
   (2*fst p+1)*snd q+(2*fst q+1)*snd p).

Theorem consecutive_product_add c m n :
  consecutive_power c (m+n) = consecutive_join c (consecutive_power c m) (consecutive_power c n).
Proof.
  induction n as [|n ih].
  - rewrite Nat.add_0_r. destruct (consecutive_power c m). unfold consecutive_join. cbn [consecutive_power fst snd].
    f_equal;ring.
  - rewrite Nat.add_succ_r. cbn [consecutive_power]. rewrite ih.
    destruct (consecutive_power c m), (consecutive_power c n). unfold consecutive_join. cbn [fst snd].
    f_equal;ring.
Qed.

Theorem consecutive_product_double c n :
  let '(u,v):=consecutive_power c n in consecutive_power c (n+n)=(4*u*(u+1),2*(2*u+1)*v).
Proof.
  pose proof (consecutive_product_norm c n) as h. rewrite consecutive_product_add.
  destruct (consecutive_power c n); unfold consecutive_join; cbn [fst snd] in *. f_equal;nia.
Qed.

Theorem consecutive_product_odd_squares c n :
  let '(u,v):=consecutive_power c n in let w:=fst(consecutive_power c (S(n+n))) in
  w=c*(2*u+1+2*(c+1)*v)^2 /\ w+1=(c+1)*(2*u+1+2*c*v)^2.
Proof.
  pose proof (consecutive_product_double c n) as dbl. pose proof (consecutive_product_norm c n) as norm.
  destruct (consecutive_power c n) as [u v]. cbn [fst snd] in norm.
  cbn [consecutive_power]. rewrite dbl. cbn [fst snd].
  assert (h: c*(u*(u+1))=c*(c*(c+1)*v^2)) by now rewrite norm.
  split;nia.
Qed.

Theorem consecutive_product_order c (hc:1<=c) m n :
  fst(consecutive_power c m)<fst(consecutive_power c n) <-> (m<n)%nat.
Proof.
  assert (step:forall k, fst(consecutive_power c k)<fst(consecutive_power c (S k))).
  { intro k. destruct (consecutive_product_growth_step c hc k) as [lo _].
    destruct (consecutive_product_index_bound c hc k) as [u _]. pose proof (Nat2Z.is_nonneg k).
    assert (pos:0<c*(4*fst(consecutive_power c k)+1)) by (apply Z.mul_pos_pos;nia). nia. }
  assert (mono:forall a b, (a<b)%nat -> fst(consecutive_power c a)<fst(consecutive_power c b)).
  { intros a b h; induction h; [apply step|eapply Z.lt_trans; [eassumption|apply step]]. }
  split; [intro h; destruct (Nat.lt_trichotomy m n) as [lt|[eq|gt]]; [exact lt|subst;lia|specialize (mono _ _ gt);lia]|apply mono].
Qed.

Theorem consecutive_product_index_bracket c H (hc:1<=c) n m
  (lo:fst(consecutive_power c n)<=H) (hi:H<fst(consecutive_power c (S n))) :
  fst(consecutive_power c m)<=H <-> (m<=n)%nat.
Proof.
  pose proof (consecutive_product_order c hc n m).
  pose proof (consecutive_product_order c hc m (S n)). lia.
Qed.

Local Lemma doubled_coordinates c h :
  fst(consecutive_power c (h+h))=4*fst(consecutive_power c h)*(fst(consecutive_power c h)+1) /\
  snd(consecutive_power c (h+h))=2*(2*fst(consecutive_power c h)+1)*snd(consecutive_power c h).
Proof.
  pose proof (consecutive_product_double c h) as dbl. destruct (consecutive_power c h).
  rewrite dbl. auto.
Qed.

Local Lemma double_odd_index e t : (2^S e*(2*t+1)=2^e*(2*t+1)+2^e*(2*t+1))%nat.
Proof. rewrite Nat.pow_succ_r' by lia. nia. Qed.

Theorem consecutive_multiplier_odd c t :
  exists z:Z, snd(consecutive_power c (2*t+1))=2*z+1.
Proof.
  replace (2*t+1)%nat with (S(t+t)) by lia. cbn [consecutive_power].
  destruct (doubled_coordinates c t) as [_ h].
  destruct (consecutive_power c (t+t)%nat) as [u v]. cbn [fst snd] in *.
  exists (u+(2*c+1)*((2*fst(consecutive_power c t)+1)*snd(consecutive_power c t))).
  rewrite h. ring.
Qed.

Theorem consecutive_multiplier_twos c e t :
  exists z:Z, snd(consecutive_power c (2^e*(2*t+1)))=2^Z.of_nat e*(2*z+1).
Proof.
  induction e as [|e [z hz]].
  - rewrite Nat.pow_0_r,Nat.mul_1_l. change (exists z:Z, snd(consecutive_power c (2*t+1))=1*(2*z+1)). setoid_rewrite Z.mul_1_l.
    apply consecutive_multiplier_odd.
  - set (h:=(2^e*(2*t+1))%nat) in *. rewrite double_odd_index. fold h.
    rewrite (proj2 (doubled_coordinates c h)),hz,Nat2Z.inj_succ,Z.pow_succ_r by lia.
    exists (fst(consecutive_power c h)*(2*z+1)+z). ring.
Qed.

Theorem consecutive_odd_dyadic_factors c t :
  exists a b:Z, fst(consecutive_power c (2*t+1))=c*(2*a+1)^2 /\
    fst(consecutive_power c (2*t+1))+1=(c+1)*(2*b+1)^2.
Proof.
  pose proof (consecutive_product_odd_squares c t) as h.
  destruct (consecutive_power c t) as [u v]. cbv zeta in h.
  replace (2*t+1)%nat with (S(t+t)) by lia. exists (u+(c+1)*v),(u+c*v).
  destruct h as [lo hi]. split; [rewrite lo|rewrite hi];ring.
Qed.

Theorem consecutive_even_dyadic_factors c e t :
  let n:=(2^S e*(2*t+1))%nat in exists a b:Z,
    fst(consecutive_power c n)=c*(c+1)*(2^Z.of_nat(S e)*(2*a+1))^2 /\
    fst(consecutive_power c n)+1=(2*b+1)^2.
Proof.
  cbv zeta. rewrite double_odd_index. set (h:=(2^e*(2*t+1))%nat).
  destruct (consecutive_multiplier_twos c e t) as [a ha]. fold h in ha.
  pose proof (consecutive_product_norm c h) as norm. rewrite ha in norm.
  rewrite (proj1 (doubled_coordinates c h)), Nat2Z.inj_succ,Z.pow_succ_r by lia.
  exists a,(fst(consecutive_power c h)). split;nia.
Qed.

Theorem dyadic_odd_divisibility k e (z:Z) :
  (2^Z.of_nat k | 2^Z.of_nat e*(2*z+1)) <-> (k<=e)%nat.
Proof.
  revert e. induction k as [|k IH]; intros e.
  - split; [lia|intros;apply Z.divide_1_l].
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. destruct e as [|e].
    + change ((2*2^Z.of_nat k | 1*(2*z+1)) <-> (S k<=0)%nat).
      split; [intros [q eq]; assert (2*(q*2^Z.of_nat k)=2*z+1) by nia;lia|lia].
    + rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
      rewrite <-Z.mul_assoc. split.
      * intros [q eq]. apply le_n_S, IH. exists q. nia.
      * intro le. apply le_S_n in le. apply IH in le. destruct le as [q eq]. exists q. nia.
Qed.

Theorem consecutive_dyadic_return c k e t :
  let n:=(2^e*(2*t+1))%nat in
  ((2^Z.of_nat k | fst(consecutive_power c n)) /\ (2^Z.of_nat k | snd(consecutive_power c n))) <-> (k<=e)%nat.
Proof.
  cbv zeta. destruct (consecutive_multiplier_twos c e t) as [z hz]. rewrite hz, dyadic_odd_divisibility.
  split; [tauto|intro le;split; [|exact le]].
  destruct e as [|e].
  - replace k with O by lia. apply Z.divide_1_l.
  - destruct (consecutive_even_dyadic_factors c e t) as [a [b [lo hi]]]. rewrite lo.
    assert (step:Z.of_nat(S e)=Z.of_nat k+Z.of_nat(S e-k)) by (rewrite Nat2Z.inj_sub by lia;lia).
    rewrite step,Z.pow_add_r by lia.
    exists (c*(c+1)*2^Z.of_nat k*(2^Z.of_nat(S e-k)*(2*a+1))^2). ring.
Qed.

Local Lemma positive_dyadic_index n : (0<n)%nat -> exists e t, n=(2^e*(2*t+1))%nat.
Proof.
  induction n using lt_wf_ind. intro pos.
  pose proof (Nat.div_mod n 2 ltac:(lia)) as div. pose proof (Nat.mod_upper_bound n 2 ltac:(lia)) as bound.
  destruct (Nat.eq_dec (n mod 2) 1) as [odd|even].
  - exists O,(n/2)%nat. rewrite Nat.pow_0_r,Nat.mul_1_l. lia.
  - assert (0<n/2<n)%nat by lia.
    destruct (H (n/2)%nat ltac:(lia) ltac:(lia)) as [e [t eq]].
    exists (S e),t. rewrite double_odd_index,<-eq. lia.
Qed.

Theorem consecutive_dyadic_return_iff c k n :
  ((2^Z.of_nat k | fst(consecutive_power c n)) /\ (2^Z.of_nat k | snd(consecutive_power c n))) <->
  (2^Z.of_nat k | Z.of_nat n).
Proof.
  destruct (Nat.eq_dec n 0) as [->|nz]; [cbn;split;auto using Z.divide_0_r|].
  destruct (positive_dyadic_index n ltac:(lia)) as [e [t ->]].
  rewrite Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add,Nat2Z.inj_mul.
  change (Z.of_nat 2) with 2. change (Z.of_nat 1) with 1.
  rewrite dyadic_odd_divisibility. apply consecutive_dyadic_return.
Qed.

Theorem consecutive_multiplier_shift c m e t :
  let h:=(2^e*(2*t+1))%nat in exists z:Z,
  snd(consecutive_power c (m+h))-snd(consecutive_power c m)=2^Z.of_nat e*(2*z+1).
Proof.
  cbv zeta. destruct (consecutive_multiplier_twos c e t) as [z hv].
  destruct (proj2 (consecutive_dyadic_return c e e t) (Nat.le_refl e)) as [[w hu] _].
  rewrite consecutive_product_add. unfold consecutive_join; cbn [snd]. rewrite hu,hv.
  exists (fst(consecutive_power c m)*(2*z+1)+z+w*snd(consecutive_power c m)). ring.
Qed.

Theorem consecutive_multiplier_isometry c m h k :
  (2^Z.of_nat k | snd(consecutive_power c (m+h))-snd(consecutive_power c m)) <->
  (2^Z.of_nat k | Z.of_nat h).
Proof.
  destruct (Nat.eq_dec h 0) as [->|nz]; [rewrite Nat.add_0_r,Z.sub_diag;reflexivity|].
  destruct (positive_dyadic_index h ltac:(lia)) as [e [t ->]].
  destruct (consecutive_multiplier_shift c m e t) as [z eq].
  rewrite eq,Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add,Nat2Z.inj_mul.
  change (Z.of_nat 2) with 2. change (Z.of_nat 1) with 1.
  rewrite !dyadic_odd_divisibility. reflexivity.
Qed.

Theorem consecutive_multiplier_phase c y k :
  exists n, (n<2^k)%nat /\ (2^Z.of_nat k | y-snd(consecutive_power c n)).
Proof.
  induction k as [|k [n [hn [q hq]]]].
  - exists O. split; [cbn;lia|apply Z.divide_1_l].
  - destruct (consecutive_multiplier_shift c n k 0) as [z hz]. change (2*0+1)%nat with 1%nat in hz.
    rewrite Nat.mul_1_r in hz. rewrite Nat.pow_succ_r',Nat2Z.inj_succ,Z.pow_succ_r by lia.
    pose proof (Z.div_mod q 2 ltac:(lia)) as dm. pose proof (Z.mod_pos_bound q 2 ltac:(lia)) as bounds.
    destruct (Z.eq_dec (q mod 2) 0) as [even|odd].
    + exists n. split; [lia|exists (q/2); nia].
    + exists (n+2^k)%nat. split; [lia|exists (q/2-z);nia].
Qed.

Theorem consecutive_branch_parity c n :
  (2 | fst(consecutive_power c n)-c*snd(consecutive_power c n)).
Proof.
  induction n as [|n [q hq]]; [exists 0;cbn;ring|].
  cbn [consecutive_power]. destruct (consecutive_power c n) as [a b]. cbn [fst snd] in *.
  exists (q+c*b); nia.
Qed.

Theorem dyadic_root_separation k x a (parity:(2|x-a))
  (hit:(2^Z.of_nat k | x*(x+1)-a*(a+1))) : (2^Z.of_nat k | x-a).
Proof.
  destruct parity as [j hj].
  replace (x*(x+1)-a*(a+1)) with ((x+a+1)*(x-a)) in hit by ring.
  apply Z.gauss with (m:=x+a+1); [exact hit|].
  clear hit. apply Z.bezout_1_gcd.
  induction k as [|k [r [s eq]]].
  - exists 1,0; cbn; ring.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
    exists (-(j+a)*r),(1-2*(j+a)*s).
    pose proof (f_equal (fun z:Z => 2*(-(j+a))*z) eq) as scaled.
    cbn beta in scaled. nia.
Qed.

Theorem consecutive_dyadic_orbit c x y k :
  (exists n, (n<2^(S k))%nat /\ (2^Z.of_nat(S k) | x-fst(consecutive_power c n)) /\
    (2^Z.of_nat(S k) | y-snd(consecutive_power c n))) <->
  (2 | x-c*y) /\ (2^Z.of_nat(S k) | x*(x+1)-c*(c+1)*y^2).
Proof.
  set (M:=2^Z.of_nat(S k)). assert (even: M=2*2^Z.of_nat k) by
    (unfold M; rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia; reflexivity).
  assert (transfer:forall n, (M|y-snd(consecutive_power c n)) ->
    ((M|x-fst(consecutive_power c n)) <-> (2|x-c*y) /\ (M|x*(x+1)-c*(c+1)*y^2))).
  { intros n [j hy]. pose proof (consecutive_product_norm c n) as norm.
    destruct (consecutive_branch_parity c n) as [p parity].
    set (a:=fst(consecutive_power c n)) in *. set (b:=snd(consecutive_power c n)) in *.
    assert (eq: x*(x+1)-c*(c+1)*y^2=(x-a)*(x+a+1)-M*(c*(c+1)*j*(y+b))) by nia.
    split.
    - intros [w hw]. split.
      + exists (w*2^Z.of_nat k+p-c*j*2^Z.of_nat k). nia.
      + exists (w*(x+a+1)-c*(c+1)*j*(y+b)). rewrite eq,hw. ring.
    - intros [[q hq] [r hr]]. apply dyadic_root_separation.
      + exists (q-p+c*j*2^Z.of_nat k);nia.
      + exists (r+c*(c+1)*j*(y+b)). nia. }
  split.
  - intros [n [_ [hx hy]]]. exact (proj1 (transfer n hy) hx).
  - intro good. destruct (consecutive_multiplier_phase c y (S k)) as [n [hn hy]].
    exists n. split; [exact hn|]. split; [now apply (proj2 (transfer n hy))|exact hy].
Qed.

Definition quadratic_lift_step (A:Z) (p:Z*Z) :=
  let x := fst p - snd p * (fst p * (fst p+1)-A) in
  (x, snd p * (2-snd p*(2*x+1))).

Fixpoint quadratic_lift (A:Z) (r:nat) : Z*Z :=
  match r with O => (0,1) | S j => quadratic_lift_step A (quadratic_lift A j) end.

Theorem quadratic_lift_double A M x b (hf:(M|x*(x+1)-A)) (hi:(M|1-b*(2*x+1))) :
  let p:=quadratic_lift_step A (x,b) in
  (M^2|fst p*(fst p+1)-A) /\ (M^2|1-snd p*(2*fst p+1)) /\ (M|fst p-x).
Proof.
  destruct hf as [f hf], hi as [i hi]. cbn [quadratic_lift_step fst snd].
  set (u:=x-b*(x*(x+1)-A)).
  assert (eu: u*(u+1)-A=(x*(x+1)-A)*((1-b*(2*x+1))+b^2*(x*(x+1)-A))) by (unfold u; ring).
  assert (ei: 1-b*(2*u+1)=(1-b*(2*x+1))+2*b^2*(x*(x+1)-A)) by (unfold u; ring).
  split; [exists (f*(i+b^2*f)); rewrite eu,hf,hi; ring|]. split.
  - exists ((i+2*b^2*f)^2). replace (1-b*(2-b*(2*u+1))*(2*u+1)) with ((1-b*(2*u+1))^2) by ring.
    rewrite ei,hf,hi. ring.
  - exists (-b*f). unfold u. rewrite hf. ring.
Qed.

Local Lemma lift_power_dvd (a b:nat) (h:(a<=b)%nat) : (2^Z.of_nat a|2^Z.of_nat b).
Proof.
  pose proof (proj2 (dyadic_odd_divisibility a b 0) h) as d.
  replace (2^Z.of_nat b*(2*0+1)) with (2^Z.of_nat b) in d by ring. exact d.
Qed.

Theorem quadratic_lift_precision A r (ha:(2|A)) :
  let p:=quadratic_lift A r in let M:=2^Z.of_nat (2^r)%nat in
  (M|fst p*(fst p+1)-A) /\ (M|1-snd p*(2*fst p+1)) /\ (2|fst p).
Proof.
  induction r as [|r IH].
  - change ((2|0-A) /\ (2|0) /\ (2|0)). destruct ha as [j hj].
    repeat split; [exists (-j)|exists 0|exists 0]; lia.
  - destruct (quadratic_lift A r) as [x b] eqn:p in IH.
    destruct IH as [hf [hi hx]]. pose proof (quadratic_lift_double A _ x b hf hi) as [df [di dx]].
    cbn [quadratic_lift]. rewrite p.
    assert (power:2^Z.of_nat (2^(S r))%nat = (2^Z.of_nat (2^r)%nat)^2).
    { replace (2^(S r))%nat with ((2^r)+(2^r))%nat by (cbn; lia).
      rewrite Nat2Z.inj_add,Z.pow_add_r by lia. ring. }
    rewrite power. split; [exact df|]. split; [exact di|].
    assert (pos:(0<2^r)%nat) by (pose proof (Nat.pow_nonzero 2 r ltac:(lia)); lia).
    pose proof (lift_power_dvd 1 (2^r) pos) as dm.
    pose proof (Z.divide_add_r _ _ _ (Z.divide_trans _ _ _ dm dx) hx) as sum.
    cbn [fst] in sum.
    replace (fst (quadratic_lift_step A (x,b)) - x+x) with (fst (quadratic_lift_step A (x,b))) in sum by ring.
    exact sum.
Qed.

Theorem quadratic_lift_branch A x s k r (ha:(2|A)) (hk:(k<=2^r)%nat)
    (hp:(2|x-s)) (hit:(2^Z.of_nat k | x*(x+1)-A)) :
  let e:=fst(quadratic_lift A r) in (2^Z.of_nat k | x-(if Z.even s then e else -1-e)).
Proof.
  pose proof (quadratic_lift_precision A r ha) as [hf [_ he]].
  set (e:=fst(quadratic_lift A r)) in *. cbn beta iota zeta.
  pose proof (Z.divide_sub_r _ _ _ hit (Z.divide_trans _ _ _ (lift_power_dvd _ _ hk) hf)) as hd.
  destruct hp as [p hp], he as [j he]. destruct (Z.even s) eqn:hs.
  - apply Z.even_spec in hs. destruct hs as [t ht].
    apply dyadic_root_separation; [exists (p+t-j);lia|].
    replace (x*(x+1)-e*(e+1)) with ((x*(x+1)-A)-(e*(e+1)-A)) by ring. exact hd.
  - assert (ho: Z.Odd s) by (apply Z.odd_spec; rewrite <- Z.negb_even,hs; reflexivity).
    destruct ho as [t ht]. apply dyadic_root_separation; [exists (p+t+j+1);lia|].
    replace (x*(x+1)-(-1-e)*(-1-e+1)) with ((x*(x+1)-A)-(e*(e+1)-A)) by ring. exact hd.
Qed.

Theorem consecutive_dyadic_root_recovery c n k r (hk:(k<=2^r)%nat) :
  let u:=fst(consecutive_power c n) in let y:=snd(consecutive_power c n) in
  let e:=fst(quadratic_lift (c*(c+1)*y^2) r) in
  (2^Z.of_nat k | u-(if Z.even (c*y) then e else -1-e)).
Proof.
  intros u y e. apply quadratic_lift_branch; [|exact hk|apply consecutive_branch_parity|].
  - destruct (Z.Even_or_Odd c) as [[j h]|[j h]].
    + exists (j*(c+1)*y^2). rewrite h. ring.
    + exists (c*(j+1)*y^2). rewrite h. ring.
  - exists 0. unfold u,y. rewrite consecutive_product_norm. ring.
Qed.

Theorem consecutive_lower_fiber c y n k :
  let u:=fst(consecutive_power c n) in let v:=snd(consecutive_power c n) in
  (exists j, (j<2^(S k))%nat /\ (2^Z.of_nat(S k)|u-fst(consecutive_power c j)) /\
    (2^Z.of_nat(S k)|y-snd(consecutive_power c j))) <->
    (2|c*(y-v)) /\ (2^Z.of_nat(S k)|c*(c+1)*(y^2-v^2)).
Proof.
  intros u v. rewrite consecutive_dyadic_orbit.
  pose proof (consecutive_product_norm c n) as norm. fold u v in norm.
  destruct (consecutive_branch_parity c n) as [p hp]. fold u v in hp.
  split; intros [[q hq] [j hj]].
  - split; [exists (p-q);nia|exists (-j);rewrite norm in hj;nia].
  - split; [exists (p-q);nia|exists (-j);rewrite norm;nia].
Qed.

Theorem dyadic_square_descent M T y e :
  (4^Z.of_nat e*M|y^2-4^Z.of_nat e*T) <->
  exists z, y=2^Z.of_nat e*z /\ (M|z^2-T).
Proof.
  revert y. induction e as [|e IH]; intro y.
  - change ((1*M|y^2-1*T) <-> exists z,y=1*z /\ (M|z^2-T)).
    setoid_rewrite Z.mul_1_l. split; [intro h;exists y;auto|intros [z [-> h]];exact h].
  - rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia. split.
    + intros [h hh]. destruct (Z.Even_or_Odd y) as [[w hw]|[w hw]]; rewrite hw in hh.
      * assert (d:(4^Z.of_nat e*M|w^2-4^Z.of_nat e*T)) by (exists h;nia).
        destruct (proj1 (IH w) d) as [z [hz dz]]. exists z. split; [rewrite hw,hz;ring|exact dz].
      * ring_simplify in hh. lia.
    + intros [z [hy hz]].
      destruct (proj2 (IH (2^Z.of_nat e*z)) (ex_intro _ z (conj eq_refl hz))) as [h hh].
      exists h. rewrite hy. nia.
Qed.

Theorem dyadic_odd_square_fiber b y k :
  let R:=2*b+1 in (4*2^Z.of_nat k|y^2-R^2) <->
    (2*2^Z.of_nat k|y-R) \/ (2*2^Z.of_nat k|y+R).
Proof.
  intro R. split.
  - intros [h hh]. destruct (Z.Even_or_Odd y) as [[w hw]|[w hw]]; unfold R in hh; rewrite hw in hh.
    + ring_simplify in hh. lia.
    + assert (hit:(2^Z.of_nat k|w*(w+1)-b*(b+1))) by (exists h;nia).
      destruct (Z.Even_or_Odd (w-b)) as [[p hp]|[p hp]].
      * assert (par:(2|w-b)) by (exists p;lia).
        destruct (dyadic_root_separation k w b par hit) as [j hj]. left. exists j. unfold R. nia.
      * assert (par:(2|w-(-1-b))) by (exists (p+b+1);lia).
        replace (b*(b+1)) with ((-1-b)*(-1-b+1)) in hit by ring.
        destruct (dyadic_root_separation k w (-1-b) par hit) as [j hj]. right. exists j. unfold R. nia.
  - intros [[j hj]|[j hj]].
    + exists (j*(R+2^Z.of_nat k*j)). replace y with (R+j*(2*2^Z.of_nat k)) by lia. ring.
    + exists (j*(-R+2^Z.of_nat k*j)). replace y with (-R+j*(2*2^Z.of_nat k)) by lia. ring.
Qed.

Theorem dyadic_square_lift_fiber A y k r (ha:(2|A)) (hk:(k<=2^r)%nat) :
  let R:=2*fst(quadratic_lift A r)+1 in
  (4*2^Z.of_nat k|y^2-(4*A+1)) <-> (2*2^Z.of_nat k|y-R) \/ (2*2^Z.of_nat k|y+R).
Proof.
  intro R. pose proof (quadratic_lift_precision A r ha) as [hf [_ _]].
  destruct (Z.divide_trans _ _ _ (lift_power_dvd _ _ hk) hf) as [h hh].
  pose proof (dyadic_odd_square_fiber (fst(quadratic_lift A r)) y k) as fiber.
  cbn zeta in fiber; fold R in fiber.
  rewrite <- fiber. assert (delta:R^2-(4*A+1)=h*(4*2^Z.of_nat k)) by (unfold R;nia).
  split; intros [j hj]; [exists (j-h)|exists (j+h)];nia.
Qed.

Theorem dyadic_square_zero_fiber y e :
  ((4^Z.of_nat e|y^2) <-> (2^Z.of_nat e|y)) /\ ((4^Z.of_nat e*2|y^2) <-> (2^Z.of_nat e*2|y)).
Proof.
  pose proof (dyadic_square_descent 1 0 y e) as a. pose proof (dyadic_square_descent 2 0 y e) as b.
  rewrite !Z.mul_0_r,!Z.sub_0_r,Z.mul_1_r in a. rewrite !Z.mul_0_r,!Z.sub_0_r in b. rewrite a,b.
  split;split.
  - intros [z [h _]]. exists z. lia.
  - intros [z h]. exists z. split;[lia|apply Z.divide_1_l].
  - intros [z [hy [j hj]]]. destruct (Z.Even_or_Odd z) as [[w hw]|[w hw]].
    + exists w. rewrite hy,hw. ring.
    + rewrite hw in hj. ring_simplify in hj. lia.
  - intros [w hw]. exists (2*w). split;[rewrite hw;ring|exists (2*w^2);ring].
Qed.

Theorem dyadic_odd_square_existence T k :
  (exists w,(8*2^Z.of_nat k|(2*w+1)^2-T)) <-> (8|T-1).
Proof.
  split.
  - intros [w [j h]]. destruct (Z.Even_or_Odd w) as [[v hv]|[v hv]].
    + exists (v*(w+1)-2^Z.of_nat k*j). rewrite hv in *. nia.
    + exists (w*(v+1)-2^Z.of_nat k*j). rewrite hv in *. nia.
  - intros [a ha]. assert (ha2:(2|2*a)) by (exists a;ring).
    pose proof (quadratic_lift_precision (2*a) (S k) ha2) as [hf [_ _]].
    assert (le:forall r,(r<2^r)%nat) by (induction r;cbn;lia).
    destruct (Z.divide_trans _ _ _ (lift_power_dvd (S k) _ (Nat.lt_le_incl _ _ (le (S k)))) hf) as [j hj].
    rewrite Nat2Z.inj_succ,Z.pow_succ_r in hj by lia.
    exists (fst(quadratic_lift (2*a) (S k))),j. nia.
Qed.

Theorem weighted_square_reduction g M d i X y (inv:(M|d*i-1)) :
  (g*M|g*d*y^2-X) <-> exists U,X=g*U /\ (M|y^2-i*U).
Proof.
  destruct inv as [b hb]. split.
  - intros [h hh]. exists (d*y^2-M*h). split; [nia|].
    exists (i*h-b*y^2). pose proof (f_equal (fun z => z*y^2) hb) as eq. cbn beta in eq. nia.
  - intros [U [-> [j hj]]]. exists (d*j+b*U).
    pose proof (f_equal (fun z => g*U*z) hb) as e1.
    pose proof (f_equal (fun z => g*d*z) hj) as e2. cbn beta in e1,e2. nia.
Qed.

Theorem consecutive_product_subtract c m n :
  let a:=consecutive_power c m in let b:=consecutive_power c (m+n) in
  fst(consecutive_power c n)=fst b+fst a+2*fst b*fst a-2*c*(c+1)*snd b*snd a /\
  snd(consecutive_power c n)=(2*fst a+1)*snd b-(2*fst b+1)*snd a.
Proof.
  intros a b. unfold b. rewrite consecutive_product_add. unfold consecutive_join, a. cbn [fst snd].
  pose proof (consecutive_product_norm c m) as h.
  pose proof (f_equal (fun z => (2*fst(consecutive_power c n)+1)*z) h) as hu.
  pose proof (f_equal (fun z => snd(consecutive_power c n)*z) h) as hv. cbn beta in hu,hv. split;nia.
Qed.

Theorem consecutive_reflected_return c m n k (ret:(2^Z.of_nat k|Z.of_nat m+Z.of_nat n)) :
  (2^Z.of_nat k|fst(consecutive_power c n)-fst(consecutive_power c m)) /\
  (2^Z.of_nat k|snd(consecutive_power c n)+snd(consecutive_power c m)).
Proof.
  rewrite <- Nat2Z.inj_add in ret.
  destruct (proj2 (consecutive_dyadic_return_iff c k (m+n)) ret) as [[p hp] [q hq]].
  destruct (consecutive_product_subtract c m n) as [hu hv]. rewrite hp,hq in hu,hv. split.
  - exists ((1+2*fst(consecutive_power c m))*p-2*c*(c+1)*q*snd(consecutive_power c m)). nia.
  - exists ((2*fst(consecutive_power c m)+1)*q-2*p*snd(consecutive_power c m)). nia.
Qed.

Theorem consecutive_multiplier_difference c n m k :
  (2^Z.of_nat k|snd(consecutive_power c n)-snd(consecutive_power c m)) <-> (2^Z.of_nat k|Z.of_nat n-Z.of_nat m).
Proof.
  assert (forward:forall a b, (a<=b)%nat ->
    ((2^Z.of_nat k|snd(consecutive_power c b)-snd(consecutive_power c a)) <-> (2^Z.of_nat k|Z.of_nat b-Z.of_nat a))).
  { intros a b le. pose proof (consecutive_multiplier_isometry c a (b-a) k) as d.
    replace (a+(b-a))%nat with b in d by lia. rewrite Nat2Z.inj_sub in d by lia. exact d. }
  destruct (le_dec m n) as [le|gt];[apply forward;lia|].
  pose proof (forward n m ltac:(lia)) as rev. split; intros [h hh].
  - assert (d:(2^Z.of_nat k|snd(consecutive_power c m)-snd(consecutive_power c n))) by (exists (-h);nia).
    destruct (proj1 rev d) as [j hj]. exists (-j). nia.
  - assert (d:(2^Z.of_nat k|Z.of_nat m-Z.of_nat n)) by (exists (-h);nia).
    destruct (proj2 rev d) as [j hj]. exists (-j). nia.
Qed.

Theorem consecutive_multiplier_reflection c n m k :
  (2^Z.of_nat k|snd(consecutive_power c n)+snd(consecutive_power c m)) <-> (2^Z.of_nat k|Z.of_nat n+Z.of_nat m).
Proof.
  split;[|intro h;rewrite Z.add_comm in h;exact (proj2 (consecutive_reflected_return c m n k h))].
  intros [h hh]. set (p:=((2^k-1)*m)%nat).
  assert (pos:(0<2^k)%nat) by (pose proof (Nat.pow_nonzero 2 k ltac:(lia));lia).
  assert (ret:(2^Z.of_nat k|Z.of_nat m+Z.of_nat p)).
  { exists (Z.of_nat m). unfold p. rewrite Nat2Z.inj_mul,Nat2Z.inj_sub by lia. rewrite Nat2Z.inj_pow. change (Z.of_nat m+(2^Z.of_nat k-1)*Z.of_nat m=Z.of_nat m*2^Z.of_nat k). ring. }
  destruct (proj2 (consecutive_reflected_return c m p k ret)) as [j hj].
  assert (d:(2^Z.of_nat k|snd(consecutive_power c n)-snd(consecutive_power c p))) by (exists (h-j);nia).
  destruct (proj1 (consecutive_multiplier_difference c n p k) d) as [i hi].
  destruct ret as [t ht]. exists (i+t). nia.
Qed.

Fixpoint consecutive_phase (c y:Z) (k:nat) : nat :=
  match k with O => O | S j =>
    let a:=consecutive_phase c y j in
    if Zdivide_dec (2^Z.of_nat (S j)) (y-snd(consecutive_power c a)) then a else (a+2^j)%nat end.

Theorem consecutive_phase_decode c y k :
  (consecutive_phase c y k<2^k)%nat /\ (2^Z.of_nat k|y-snd(consecutive_power c (consecutive_phase c y k))).
Proof.
  induction k as [|k [ha [q hq]]].
  - split;[cbn;lia|apply Z.divide_1_l].
  - cbn [consecutive_phase]. set (a:=consecutive_phase c y k) in *.
    destruct (Zdivide_dec (2^Z.of_nat(S k)) (y-snd(consecutive_power c a))) as [good|bad].
    + split;[cbn;lia|exact good].
    + split;[cbn;lia|]. pose proof (consecutive_multiplier_shift c a k 0) as shift.
      cbn zeta in shift. replace (2^k*(2*0+1))%nat with (2^k)%nat in shift by lia.
      destruct shift as [z hz]. rewrite Nat2Z.inj_succ,Z.pow_succ_r in bad |- * by lia.
      destruct (Z.Even_or_Odd q) as [[j hj]|[j hj]].
      * exfalso;apply bad;exists j;nia.
      * exists (j-z). rewrite hj in hq. nia.
Qed.

Theorem consecutive_signed_phase_class c y n k :
  let a:=consecutive_phase c y k in
  ((2^Z.of_nat k|snd(consecutive_power c n)-y) <-> (2^Z.of_nat k|Z.of_nat n-Z.of_nat a)) /\
  ((2^Z.of_nat k|snd(consecutive_power c n)+y) <-> (2^Z.of_nat k|Z.of_nat n+Z.of_nat a)).
Proof.
  intro a. destruct (proj2 (consecutive_phase_decode c y k)) as [j hj]. fold a in hj.
  rewrite <- (consecutive_multiplier_difference c n a k), <- (consecutive_multiplier_reflection c n a k).
  split;split;intros [h hh];[exists (h+j)|exists (h-j)|exists (h-j)|exists (h+j)];nia.
Qed.

Theorem residue_pair_first_hit S t a b (hs:0<S) :
  let f:=t+Z.min ((a-t) mod S) ((b-t) mod S) in
  t<=f /\ ((S|f-a) \/ (S|f-b)) /\
    forall j,t<=j -> ((S|j-a) \/ (S|j-b)) -> f<=j.
Proof.
  intro f. assert (hit:forall x,(S|t+(x-t) mod S-x)).
  { intro x. exists (-((x-t)/S)). rewrite Z.mod_eq by lia. ring. }
  assert (lower:forall x j,t<=j -> (S|j-x) -> (x-t) mod S<=j-t).
  { intros x j hj [q hq]. replace (x-t) with ((j-t)+(-q)*S) by nia.
    rewrite Z.mod_add by lia. apply Z.mod_le;lia. }
  unfold f. pose proof (Z.mod_pos_bound (a-t) S hs). pose proof (Z.mod_pos_bound (b-t) S hs).
  split;[lia|]. split.
  - destruct (Z_le_dec ((a-t) mod S) ((b-t) mod S));[left;rewrite Z.min_l by lia|right;rewrite Z.min_r by lia];apply hit.
  - intros j hj [ha|hb];[pose proof (lower a j hj ha)|pose proof (lower b j hj hb)];lia.
Qed.

Definition lower_window c M m h :=
  (M|fst(consecutive_power c (m+h))-fst(consecutive_power c m)) /\
  (M|fst(consecutive_power c (S(m+h)))-fst(consecutive_power c (S m))).

Theorem consecutive_lower_recurrence c n :
  fst(consecutive_power c (S(S n)))+fst(consecutive_power c n)=
    2*(2*c+1)*fst(consecutive_power c (S n))+2*c.
Proof. cbn [consecutive_power]. destruct (consecutive_power c n) as [u v]. cbn [fst snd]. ring. Qed.

Theorem consecutive_lower_window_shift c M m h : lower_window c M m h <-> lower_window c M 0 h.
Proof.
  induction m as [|m ih];[reflexivity|]. rewrite <- ih. unfold lower_window.
  replace (S m+h)%nat with (S(m+h)) by lia.
  set (d:=fun n:nat => fst(consecutive_power c (n+h))-fst(consecutive_power c n)).
  assert (eq:d (S(S m))=2*(2*c+1)*d (S m)-d m).
  { unfold d. cbn [Nat.add]. pose proof (consecutive_lower_recurrence c (m+h)) as a.
    pose proof (consecutive_lower_recurrence c m) as b. nia. }
  change ((M|d (S m)) /\ (M|d (S(S m))) <-> (M|d m) /\ (M|d (S m))).
  rewrite eq. split;intros [[p hp] [q hq]].
  - split;[exists (2*(2*c+1)*p-q);nia|exists p;exact hp].
  - split;[exists q;exact hq|exists (2*(2*c+1)*q-p);nia].
Qed.

Theorem consecutive_lower_window_origin c M h :
  lower_window c M 0 h <-> (M|fst(consecutive_power c h)) /\ (M|2*c*(c+1)*snd(consecutive_power c h)).
Proof.
  unfold lower_window. cbn [Nat.add consecutive_power fst snd]. destruct (consecutive_power c h) as [u v].
  cbn [fst snd]. split;intros [[p hp] [q hq]];split;try (exists p;lia).
  - exists (q-(2*c+1)*p). nia.
  - exists (q+(2*c+1)*p). nia.
Qed.

Theorem dyadic_odd_factor_cancel k x a :
  (2^Z.of_nat k|x*(2*a+1)) <-> (2^Z.of_nat k|x).
Proof.
  split;[intro h|intros [j hj];exists (j*(2*a+1));rewrite hj;ring].
  apply Z.gauss with (m:=2*a+1);[now rewrite Z.mul_comm|]. apply Z.bezout_1_gcd.
  clear h. induction k as [|k [r [s eq]]].
  - exists 1,0;cbn;ring.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. exists (-a*r),(1-2*a*s).
    pose proof (f_equal (fun z => (-2*a)*z) eq) as scaled. cbn beta in scaled. nia.
Qed.

Theorem consecutive_weighted_multiplier c w k n :
  (2^Z.of_nat k|w*snd(consecutive_power c n)) <-> (2^Z.of_nat k|w*Z.of_nat n).
Proof.
  destruct (Nat.eq_dec n 0) as [->|nz];[reflexivity|].
  destruct (positive_dyadic_index n ltac:(lia)) as [e [t ->]].
  destruct (consecutive_multiplier_twos c e t) as [z hz]. rewrite hz.
  rewrite Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add,Nat2Z.inj_mul.
  change ((2^Z.of_nat k|w*(2^Z.of_nat e*(2*z+1))) <-> (2^Z.of_nat k|w*(2^Z.of_nat e*(2*Z.of_nat t+1)))).
  now rewrite !Z.mul_assoc,!dyadic_odd_factor_cancel.
Qed.

Theorem consecutive_lower_even_window c k s :
  lower_window c (2^Z.of_nat k) 0 (2*s)%nat <-> (2^Z.of_nat k|4*c*(c+1)*Z.of_nat s).
Proof.
  rewrite consecutive_lower_window_origin, <- (consecutive_weighted_multiplier c (4*c*(c+1)) k s).
  replace (2*s)%nat with (s+s)%nat by lia. pose proof (consecutive_product_double c s) as dbl.
  pose proof (consecutive_product_norm c s) as norm. destruct (consecutive_power c s) as [u v].
  rewrite dbl. cbn [fst snd] in *. replace (2*c*(c+1)*(2*(2*u+1)*v)) with ((4*c*(c+1)*v)*(2*u+1)) by ring.
  rewrite dyadic_odd_factor_cancel. split; [tauto|]. intros [j hj];split;[exists (j*v);replace (4*u*(u+1)) with ((4*c*(c+1)*v)*v) by (replace (4*u*(u+1)) with (4*(u*(u+1))) by ring;rewrite norm;ring);rewrite hj;ring|exists j;exact hj].
Qed.

Theorem consecutive_lower_window_period c k m h :
  lower_window c (2^Z.of_nat k) m h <->
  (2^Z.of_nat k|c) \/ ((2|Z.of_nat h) /\ (2^Z.of_nat k|2*c*(c+1)*Z.of_nat h)).
Proof.
  rewrite consecutive_lower_window_shift. destruct (Nat.Even_or_Odd h) as [[s ->]|[s ->]].
  - rewrite consecutive_lower_even_window,Nat2Z.inj_mul. change
      ((2^Z.of_nat k|4*c*(c+1)*Z.of_nat s) <-> (2^Z.of_nat k|c) \/
      ((2|2*Z.of_nat s) /\ (2^Z.of_nat k|2*c*(c+1)*(2*Z.of_nat s)))).
    split;[intros [j hj];right;split;[exists (Z.of_nat s);ring|exists j;nia]|].
    intros [[j hj]|[_ [j hj]]];[exists (4*j*(c+1)*Z.of_nat s);rewrite hj;ring|exists j;nia].
  - rewrite consecutive_lower_window_origin. destruct (consecutive_odd_dyadic_factors c s) as [a [b [hu _]]].
    rewrite hu. replace (c*(2*a+1)^2) with ((c*(2*a+1))*(2*a+1)) by ring.
    rewrite !dyadic_odd_factor_cancel. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
    split;[tauto|]. intros [[j hj]|[[j hj] _]].
    + split;[exists j;exact hj|exists (2*j*(c+1)*snd(consecutive_power c (2*s+1)));nia].
    + change (2*Z.of_nat s+1=j*2) in hj. lia.
Qed.

Theorem consecutive_scaled_divisor N w s (pos:0<N) :
  0<N/Z.gcd N w /\ ((N|w*s) <-> (N/Z.gcd N w|s)).
Proof.
  set (g:=Z.gcd N w). assert (gn:g<>0) by
    (unfold g; intro e; apply Z.gcd_eq_0 in e;lia).
  pose proof (Z.gcd_nonneg N w). fold g in H.
  assert (dN:(g|N)) by apply Z.gcd_divide_l.
  assert (dw:(g|w)) by apply Z.gcd_divide_r.
  assert (fac:forall a, (g|a) -> a=g*(a/g)).
  { intros a d. apply (proj2 (Z.div_exact a g gn)). now apply Z.mod_divide. }
  pose proof (fac N dN) as fn. pose proof (fac w dw) as fw.
  split;[apply Z.div_str_pos;split;[lia|now apply Z.divide_pos_le]|].
  split.
  - intros [j hj]. apply Z.gauss with (m:=w/g).
    + exists j. apply (Z.mul_cancel_l _ _ g);[exact gn|].
      replace (g*(w/g*s)) with ((g*(w/g))*s) by ring. rewrite <- fw.
      replace (g*(j*(N/g))) with (j*(g*(N/g))) by ring. rewrite <- fn. exact hj.
    + apply Z.gcd_div_gcd;[exact gn|reflexivity].
  - intros [j hj]. exists (j*(w/g)). rewrite hj.
    transitivity ((g*(w/g))*(j*(N/g)));[now rewrite <- fw|].
    replace (g*(w/g)*(j*(N/g))) with (j*(w/g)*(g*(N/g))) by ring. now rewrite <- fn.
Qed.

Definition lower_trace_period c k :=
  let N:=2^Z.of_nat k in
  if Z.eq_dec (c mod N) 0 then 1 else 2*(N/Z.gcd N (4*c*(c+1))).

Theorem consecutive_lower_window_exact_period c k m h :
  lower_window c (2^Z.of_nat k) m h <-> (lower_trace_period c k | Z.of_nat h).
Proof.
  rewrite consecutive_lower_window_period. unfold lower_trace_period.
  set (N:=2^Z.of_nat k). assert (np:0<N) by (unfold N;apply Z.pow_pos_nonneg;lia).
  destruct (Z.eq_dec (c mod N) 0) as [dc|dc].
  - apply (Z.mod_divide c N ltac:(lia)) in dc. split;[intro;apply Z.divide_1_l|tauto].
  - assert (nd:~(N|c)) by (intro hit;apply dc;now apply (Z.mod_divide c N ltac:(lia))).
    set (q:=N/Z.gcd N (4*c*(c+1))).
    assert (red:forall s, (N|2*c*(c+1)*(2*s)) <-> (q|s)).
    { intro s. replace (2*c*(c+1)*(2*s)) with (4*c*(c+1)*s) by ring.
      exact (proj2 (consecutive_scaled_divisor N _ s np)). }
    split.
    + intros [bad|[[s hs] hit]];[contradiction|].
      replace (Z.of_nat h) with (2*s) in hit |- * by lia.
      apply red in hit. destruct hit as [j hj]. exists j. rewrite hj. ring.
    + intros [j hj]. right. assert (eq:Z.of_nat h=2*(j*q)) by (rewrite hj;ring).
      rewrite eq. split;[exists (j*q);ring|]. apply red. exists j;reflexivity.
Qed.

Theorem consecutive_lower_window_least_return c k m :
  0<lower_trace_period c k /\ lower_window c (2^Z.of_nat k) m (Z.to_nat (lower_trace_period c k)) /\
  forall h, (0<h)%nat -> lower_window c (2^Z.of_nat k) m h -> lower_trace_period c k <= Z.of_nat h.
Proof.
  assert (pos:0<lower_trace_period c k).
  { unfold lower_trace_period. destruct (Z.eq_dec _ _);[lia|].
    pose proof (proj1 (consecutive_scaled_divisor (2^Z.of_nat k) (4*c*(c+1)) 0
      ltac:(apply Z.pow_pos_nonneg;lia))). lia. }
  split;[exact pos|]. split.
  - apply consecutive_lower_window_exact_period. rewrite Z2Nat.id by lia. apply Z.divide_refl.
  - intros h hp hit. apply Z.divide_pos_le;[lia|]. now apply consecutive_lower_window_exact_period in hit.
Qed.

Theorem consecutive_lower_window_lift c k m h :
  (lower_window c (2^Z.of_nat (S k)) m h -> lower_window c (2^Z.of_nat k) m h) /\
  (lower_window c (2^Z.of_nat k) m h -> lower_window c (2^Z.of_nat (S k)) m (2*h)%nat).
Proof.
  rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. split.
  - unfold lower_window;intros [d e]. assert (step:(2^Z.of_nat k|2*2^Z.of_nat k)) by (exists 2;reflexivity).
    split;[exact (Z.divide_trans _ _ _ step d)|exact (Z.divide_trans _ _ _ step e)].
  - replace (2*2^Z.of_nat k) with (2^Z.of_nat (S k)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
    rewrite !consecutive_lower_window_period,Nat2Z.inj_mul,Nat2Z.inj_succ,Z.pow_succ_r by lia.
    change ((2^Z.of_nat k|c) \/ ((2|Z.of_nat h) /\ (2^Z.of_nat k|2*c*(c+1)*Z.of_nat h)) ->
      (2*2^Z.of_nat k|c) \/ ((2|2*Z.of_nat h) /\ (2*2^Z.of_nat k|2*c*(c+1)*(2*Z.of_nat h)))).
    intro hit. right;split;[exists (Z.of_nat h);ring|]. destruct hit as [[j hj]|[_ [j hj]]].
    + exists (2*j*(c+1)*Z.of_nat h). rewrite hj;ring.
    + exists j. nia.
Qed.

Theorem consecutive_lower_period_lift c k :
  lower_trace_period c (S k)=lower_trace_period c k \/ lower_trace_period c (S k)=2*lower_trace_period c k.
Proof.
  pose proof (consecutive_lower_window_least_return c k 0) as [hp [wp _]].
  pose proof (consecutive_lower_window_least_return c (S k) 0) as [hq [wq bound]].
  apply (proj1 (consecutive_lower_window_lift c k 0 _)) in wq.
  apply consecutive_lower_window_exact_period in wq.
  apply (proj2 (consecutive_lower_window_lift c k 0 _)) in wp.
  specialize (bound (2*Z.to_nat (lower_trace_period c k))%nat ltac:(lia) wp). rewrite Nat2Z.inj_mul,Z2Nat.id in bound by lia.
  rewrite Z2Nat.id in wq by lia. destruct wq as [j eq].
  change (lower_trace_period c (S k)<=2*lower_trace_period c k) in bound.
  assert (j=1 \/ j=2) by nia. destruct H as [e|e];rewrite e in eq;nia.
Qed.

Theorem consecutive_lower_period_power c k : exists r:nat, lower_trace_period c k=2^Z.of_nat r.
Proof.
  induction k as [|k [r hr]].
  - exists 0%nat. unfold lower_trace_period. change (2^Z.of_nat 0) with 1.
    rewrite Z.mod_1_r. reflexivity.
  - destruct (consecutive_lower_period_lift c k) as [h|h].
    + exists r;now rewrite h.
    + exists (S r);rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. now rewrite h,hr.
Qed.

Theorem consecutive_lower_power_return c k j :
  (lower_trace_period c k | 2^Z.of_nat (S j)) <-> (2^Z.of_nat k | 4*c*(c+1)*2^Z.of_nat j).
Proof.
  pose proof (consecutive_lower_window_exact_period c k 0 (2*2^j)%nat) as h.
  rewrite consecutive_lower_even_window,Nat2Z.inj_mul,!Nat2Z.inj_pow in h.
  rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. symmetry;exact h.
Qed.

Theorem consecutive_lower_period_one c k : lower_trace_period c k=1 <-> (2^Z.of_nat k|c).
Proof.
  unfold lower_trace_period. set (N:=2^Z.of_nat k).
  assert (nz:N<>0) by (unfold N; apply Z.pow_nonzero;lia).
  rewrite <- (Z.mod_divide c N nz). destruct (Z.eq_dec (c mod N) 0);lia.
Qed.

Theorem consecutive_lower_period_two c k :
  lower_trace_period c k=2 <-> ~(2^Z.of_nat k|c) /\ (2^Z.of_nat k|4*c*(c+1)).
Proof.
  pose proof (consecutive_lower_power_return c k 0) as d. change (2^Z.of_nat 1) with 2 in d.
  change (2^Z.of_nat 0) with 1 in d. rewrite Z.mul_1_r in d.
  rewrite <- consecutive_lower_period_one, <- d.
  pose proof (proj1 (consecutive_lower_window_least_return c k 0)) as pos.
  split;[intro eq;rewrite eq;split;[lia|apply Z.divide_refl]|].
  intros [ne h]. pose proof (Z.divide_pos_le (lower_trace_period c k) 2 ltac:(lia) h). lia.
Qed.

Theorem consecutive_lower_precision_preimage c z e j k (factor:4*c*(c+1)=2^Z.of_nat e*(2*z+1)) :
  lower_trace_period c k=2^Z.of_nat (S(S j)) <-> k=(e+j+1)%nat.
Proof.
  destruct (consecutive_lower_period_power c k) as [r hr].
  assert (powers:forall a b:nat, (2^Z.of_nat a|2^Z.of_nat b) <-> (a<=b)%nat).
  { intros a b. pose proof (dyadic_odd_divisibility a b 0) as d.
    change (2*0+1) with 1 in d. now rewrite Z.mul_1_r in d. }
  assert (cut:forall t, (r<=S t)%nat <-> (k<=e+t)%nat).
  { intro t. rewrite <- powers, <- hr,consecutive_lower_power_return,factor.
    replace (2^Z.of_nat e*(2*z+1)*2^Z.of_nat t) with (2^Z.of_nat(e+t)*(2*z+1))
      by (rewrite Nat2Z.inj_add,Z.pow_add_r by lia;ring).
    apply dyadic_odd_divisibility. }
  pose proof (cut j) as a. pose proof (cut (S j)) as b. rewrite hr.
  split.
  - intro eq. assert ((r<=S(S j))%nat) by (apply powers;rewrite eq;apply Z.divide_refl).
    assert ((S(S j)<=r)%nat) by (apply powers;rewrite eq;apply Z.divide_refl). lia.
  - intro hk. replace r with (S(S j)) by lia. reflexivity.
Qed.

Theorem consecutive_lower_precision_plateaus c x z a e k
  (seed:c=2^Z.of_nat a*(2*x+1)) (weight:4*c*(c+1)=2^Z.of_nat e*(2*z+1)) :
  (lower_trace_period c k=1 <-> (k<=a)%nat) /\ (lower_trace_period c k=2 <-> (a<k /\ k<=e)%nat).
Proof.
  rewrite consecutive_lower_period_one,consecutive_lower_period_two,weight,seed,!dyadic_odd_divisibility. lia.
Qed.

Theorem consecutive_lower_precision_degenerate k :
  lower_trace_period 0 k=1 /\ lower_trace_period (-1) (S k)=2.
Proof.
  rewrite consecutive_lower_period_one,consecutive_lower_period_two.
  pose proof (dyadic_odd_divisibility (S k) 0 (-1)) as odd.
  change ((2^Z.of_nat (S k)| -1) <-> (S k<=0)%nat) in odd.
  split;[apply Z.divide_0_r|]. split;[intros d;apply odd in d;lia|change (2^Z.of_nat (S k)|0);apply Z.divide_0_r].
Qed.

Theorem signed_dyadic_factor w (nw:w<>0) : exists (e:nat) (z:Z), w=2^Z.of_nat e*(2*z+1).
Proof.
  set (n:=Z.to_nat (Z.abs w)).
  assert (a:Z.of_nat n=Z.abs w) by (unfold n;rewrite Z2Nat.id;[reflexivity|apply Z.abs_nonneg]).
  assert (np:(0<n)%nat) by lia.
  destruct (positive_dyadic_index n np) as [e [t h]].
  apply (f_equal Z.of_nat) in h. rewrite Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add,Nat2Z.inj_mul in h.
  change (Z.of_nat n=2^Z.of_nat e*(2*Z.of_nat t+1)) in h. rewrite a in h.
  exists e. destruct (Z_le_dec 0 w).
  - exists (Z.of_nat t). rewrite Z.abs_eq in h by lia. exact h.
  - exists (-Z.of_nat t-1). rewrite Z.abs_neq in h by lia. nia.
Qed.

Theorem consecutive_lower_period_spectrum c p (hc:c<>0) (hn:c<> -1) :
  (exists k, lower_trace_period c k=p) <-> exists r:nat, p=2^Z.of_nat r.
Proof.
  split;[intros [k <-];apply consecutive_lower_period_power|]. intros [r ->].
  destruct (signed_dyadic_factor (4*c*(c+1)) ltac:(intro h;apply Z.mul_eq_0 in h;nia)) as [e [z f]].
  assert (four:forall k, lower_trace_period c k=4 <-> k=S e).
  { intro k. pose proof (consecutive_lower_precision_preimage c z e 0 k f) as h.
    change (2^Z.of_nat 2) with 4 in h. replace (e+0+1)%nat with (S e) in h by lia. exact h. }
  destruct r as [|[|j]].
  - exists 0%nat. change (2^Z.of_nat 0) with 1. apply consecutive_lower_period_one,Z.divide_1_l.
  - exists e. change (2^Z.of_nat 1) with 2.
    assert (a:lower_trace_period c (S e)=4) by (apply four;reflexivity).
    assert (b:lower_trace_period c e<>4) by (intro h;apply four in h;lia).
    pose proof (consecutive_lower_period_lift c e). lia.
  - exists (e+j+1)%nat. apply (proj2 (consecutive_lower_precision_preimage c z e j _ f));reflexivity.
Qed.

Theorem dyadic_neighbor_divides c d :
  (2^Z.of_nat d|c*(c+1)) <-> (2^Z.of_nat d|c) \/ (2^Z.of_nat d|c+1).
Proof.
  split;[intro hit|intros [a|b]].
  - destruct (Z.Even_or_Odd c) as [[t ht]|[t ht]].
    + left. apply (dyadic_odd_factor_cancel d c t). now rewrite <- ht.
    + right. apply (dyadic_odd_factor_cancel d (c+1) t). now rewrite <- ht,Z.mul_comm.
  - destruct a as [i hi]. exists (i*(c+1));rewrite hi;ring.
  - destruct b as [i hi]. exists (i*c);rewrite hi;ring.
Qed.

Theorem consecutive_lower_parameter_cut c d j :
  (lower_trace_period c (d+j+2) | 2^Z.of_nat (S j)) <->
  (2^Z.of_nat d|c) \/ (2^Z.of_nat d|c+1).
Proof.
  rewrite consecutive_lower_power_return, <- dyadic_neighbor_divides.
  set (u:=4*2^Z.of_nat j).
  assert (lhs:2^Z.of_nat(d+j+2)=u*2^Z.of_nat d).
  { unfold u. rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. change (2^Z.of_nat 2) with 4. ring. }
  assert (rhs:4*c*(c+1)*2^Z.of_nat j=u*(c*(c+1))) by (unfold u;ring).
  assert (pos:0<u) by (unfold u;pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j) ltac:(lia) ltac:(lia));lia).
  rewrite lhs,rhs. split;intros [i hi];exists i;nia.
Qed.

Theorem consecutive_lower_parameter_two c d :
  lower_trace_period c (d+2)=2 <-> ~(2^Z.of_nat(d+2)|c) /\
  ((2^Z.of_nat d|c) \/ (2^Z.of_nat d|c+1)).
Proof.
  rewrite consecutive_lower_period_two. pose proof (consecutive_lower_parameter_cut c d 0) as h.
  rewrite Nat.add_0_r,consecutive_lower_power_return in h. change (2^Z.of_nat 0) with 1 in h.
  rewrite Z.mul_1_r in h. tauto.
Qed.

Theorem consecutive_lower_parameter_exact c d j :
  lower_trace_period c (d+j+3)=2^Z.of_nat (S(S j)) <->
  ((2^Z.of_nat d|c) \/ (2^Z.of_nat d|c+1)) /\
  ~((2^Z.of_nat (S d)|c) \/ (2^Z.of_nat (S d)|c+1)).
Proof.
  destruct (consecutive_lower_period_power c (d+j+3)) as [r hr].
  assert (powers:forall a b:nat, (2^Z.of_nat a|2^Z.of_nat b) <-> (a<=b)%nat).
  { intros a b. pose proof (dyadic_odd_divisibility a b 0) as h. change (2*0+1) with 1 in h.
    now rewrite Z.mul_1_r in h. }
  pose proof (consecutive_lower_parameter_cut c d (S j)) as hi.
  pose proof (consecutive_lower_parameter_cut c (S d) j) as lo.
  replace (d+S j+2)%nat with (d+j+3)%nat in hi by lia.
  replace (S d+j+2)%nat with (d+j+3)%nat in lo by lia.
  rewrite hr,powers in hi,lo. rewrite <- hi, <- lo,hr. split.
  - intro eq. assert ((r<=S(S j))%nat) by (apply powers;rewrite eq;apply Z.divide_refl).
    assert ((S(S j)<=r)%nat) by (apply powers;rewrite eq;apply Z.divide_refl). lia.
  - intro h. replace r with (S(S j)) by lia. reflexivity.
Qed.

Theorem consecutive_lower_parameter_cap c j : (lower_trace_period c (j+3)|2^Z.of_nat (S j)).
Proof.
  replace (j+3)%nat with (1+j+2)%nat by lia. apply consecutive_lower_parameter_cut.
  change (2^Z.of_nat 1) with 2. destruct (Z.Even_or_Odd c) as [[t ht]|[t ht]].
  - left;exists t;lia.
  - right;exists (t+1);lia.
Qed.

Theorem dyadic_half_class x d :
  ((2^Z.of_nat d|x) /\ ~(2^Z.of_nat (S d)|x)) <-> exists i, x=2^Z.of_nat d*(2*i+1).
Proof.
  split.
  - intros [[v hv] hn]. destruct (Z.Even_or_Odd v) as [[i hi]|[i hi]].
    + exfalso;apply hn;exists i. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite hv,hi;ring.
    + exists i;rewrite hv,hi;ring.
  - intros [i ->]. split;[apply Z.divide_factor_l|]. intro h.
    apply dyadic_odd_divisibility in h. lia.
Qed.

Theorem consecutive_lower_parameter_blocks c t j :
  lower_trace_period c (t+j+4)=2^Z.of_nat (S(S j)) <->
  (exists i, c=2^Z.of_nat (S t)*(2*i+1)) \/ (exists i, c+1=2^Z.of_nat (S t)*(2*i+1)).
Proof.
  replace (t+j+4)%nat with (S t+j+3)%nat by lia.
  rewrite consecutive_lower_parameter_exact, <- !dyadic_half_class.
  assert (step:forall s, (2^Z.of_nat s|2^Z.of_nat (S s))) by
    (intro s;exists 2;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
  assert (even:(2|2^Z.of_nat (S t))) by (exists (2^Z.of_nat t);rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
  assert (excl:~((2^Z.of_nat (S t)|c) /\ (2^Z.of_nat (S t)|c+1))).
  { intros [a b]. destruct (Z.divide_trans _ _ _ even a), (Z.divide_trans _ _ _ even b). lia. }
  pose proof (Z.divide_trans _ _ c (step (S t))) as down.
  pose proof (Z.divide_trans _ _ (c+1) (step (S t))) as down'. tauto.
Qed.

Theorem adjacent_block_index H i b q (hp:0<H) (bit:b=0 \/ b=1) :
  (H*(2*i+1)-b)/(2*H)=i /\ (0<=H*(2*i+1)-b<2*H*q <-> 0<=i<q).
Proof.
  assert (hb:0<=b<=1) by lia.
  assert (cut:forall v, 2*H*v<=H*(2*i+1)-b <-> v<=i).
  { intro v. split;intro h.
    - destruct (Z_le_dec v i);[lia|]. assert (0<=H*(v-i-1)) by (apply Z.mul_nonneg_nonneg;lia). nia.
    - assert (0<=H*(i-v)) by (apply Z.mul_nonneg_nonneg;lia). nia. }
  split.
  - symmetry;apply Z.div_unique with (r:=H-b);[left;lia|ring].
  - pose proof (cut 0) as lo. pose proof (cut q) as hi. rewrite Z.mul_0_r in lo. lia.
Qed.

Theorem consecutive_lower_parameter_enumeration c t j :
  let H:=2^Z.of_nat(S t) in let p:=2^Z.of_nat(S(S j)) in let i:=c/(2*H) in
  (0<=c /\ c<2^Z.of_nat(t+j+4) /\ lower_trace_period c (t+j+4)=p) <->
  0<=i /\ i<p /\ (c=H*(2*i+1) \/ c+1=H*(2*i+1)).
Proof.
  cbn zeta. rewrite consecutive_lower_parameter_blocks.
  set (H:=2^Z.of_nat(S t)). set (p:=2^Z.of_nat(S(S j))). set (i:=c/(2*H)).
  assert (hp:0<H) by (unfold H;apply Z.pow_pos_nonneg;lia).
  assert (size:2^Z.of_nat(t+j+4)=2*H*p).
  { unfold H,p. replace (t+j+4)%nat with (1+S t+S(S j))%nat by lia.
    rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. change (2^Z.of_nat 1) with 2;ring. }
  assert (decode:forall n b, (b=0 \/ b=1) -> c=H*(2*n+1)-b ->
    i=n /\ (0<=c<2*H*p <-> 0<=n<p)).
  { intros n b bit eq. unfold i. rewrite eq. now apply adjacent_block_index. }
  rewrite size. split.
  - intros [lo [hi [[n h]|[n h]]]].
    + destruct (decode n 0 ltac:(tauto) ltac:(lia)) as [-> bound]. tauto.
    + destruct (decode n 1 ltac:(tauto) ltac:(lia)) as [-> bound]. tauto.
  - intros [lo [hi [h|h]]].
    + destruct (decode i 0 ltac:(tauto) ltac:(lia)) as [_ bound]. split;[tauto|]. split;[tauto|left;now exists i].
    + destruct (decode i 1 ltac:(tauto) ltac:(lia)) as [_ bound]. split;[tauto|]. split;[tauto|right;now exists i].
Qed.
