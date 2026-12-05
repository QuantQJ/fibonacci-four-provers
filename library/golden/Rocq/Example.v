From Stdlib Require Import ZArith Ring Lia.
Open Scope Z_scope.

Definition pair := (Z * Z)%type.
Definition mul (x y : pair) : pair :=
  (fst x*fst y + snd x*snd y, fst x*snd y + snd x*fst y + snd x*snd y).
Definition conj (x : pair) : pair := (fst x+snd x, -snd x).
Definition norm (x : pair) := fst x^2 + fst x*snd x - snd x^2.
Definition trace (x : pair) := 2*fst x + snd x.
Fixpoint power (x : pair) (n : nat) : pair :=
  match n with O => (1,0) | S k => mul (power x k) x end.

Ltac coordinates :=
  unfold conj, mul, norm, trace; cbn [fst snd]; first [apply f_equal2; ring | ring].

Theorem mul_one (x : pair) : mul x (1,0) = x.
Proof. destruct x; coordinates. Qed.
Theorem mul_comm (x y : pair) : mul x y = mul y x.
Proof. coordinates. Qed.
Theorem mul_assoc (x y z : pair) : mul (mul x y) z = mul x (mul y z).
Proof. coordinates. Qed.
Theorem conj_involution (x : pair) : conj (conj x) = x.
Proof. destruct x; coordinates. Qed.
Theorem conj_product (x y : pair) : conj (mul x y) = mul (conj x) (conj y).
Proof. coordinates. Qed.
Theorem norm_conjugate (x : pair) : mul x (conj x) = (norm x,0).
Proof. coordinates. Qed.
Theorem norm_product (x y : pair) : norm (mul x y) = norm x*norm y.
Proof. coordinates. Qed.
Theorem discriminant (x : pair) : trace x^2 - 4*norm x = 5*snd x^2.
Proof. coordinates. Qed.
Theorem trace_square (x : pair) : trace (mul x x) = trace x^2 - 2*norm x.
Proof. coordinates. Qed.
Theorem trace_cube (x : pair) : trace (mul (mul x x) x) = trace x^3 - 3*norm x*trace x.
Proof. coordinates. Qed.

Theorem power_add x m n : power x (m+n)%nat = mul (power x m) (power x n).
Proof.
  induction n as [|n ih].
  - rewrite Nat.add_0_r, mul_one. reflexivity.
  - rewrite Nat.add_succ_r. cbn [power]. rewrite ih. apply mul_assoc.
Qed.
Theorem power_double x n : power x (2*n)%nat = mul (power x n) (power x n).
Proof. replace (2*n)%nat with (n+n)%nat by lia. apply power_add. Qed.
Theorem power_odd x n : power x (S (2*n)) = mul (mul (power x n) (power x n)) x.
Proof. cbn [power]. rewrite power_double. reflexivity. Qed.
Theorem norm_power x n : norm (power x n) = norm x ^ Z.of_nat n.
Proof.
  induction n as [|n ih]; [reflexivity|].
  cbn [power]. rewrite norm_product, ih, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Fixpoint fib (n : nat) : Z :=
  match n with O => 0 | S j => match j with O => 1 | S i => fib i + fib j end end.
Theorem phi_power n : power (0,1) (S n) = (fib n, fib (S n)).
Proof.
  induction n as [|n ih]; [reflexivity|].
  change (mul (power (0,1) (S n)) (0,1) = (fib (S n), fib n + fib (S n))).
  rewrite ih. coordinates.
Qed.

From Stdlib Require Import List NArith.
Import ListNotations.

Fixpoint digit_value (bs : list bool) : nat :=
  match bs with
  | [] => O
  | b :: rest => if b then S (2 * digit_value rest)%nat else (2 * digit_value rest)%nat
  end.

Theorem digit_value_bound bs : (digit_value bs < 2 ^ length bs)%nat.
Proof.
  induction bs as [|b rest ih]; [exact (Nat.lt_0_succ 0)|].
  destruct b; cbn [digit_value length]; rewrite Nat.pow_succ_r'; lia.
Qed.

Fixpoint positive_bits (p : positive) : list bool :=
  match p with
  | xH => [true]
  | xO q => false :: positive_bits q
  | xI q => true :: positive_bits q
  end.
Definition bits (n : nat) : list bool :=
  match N.of_nat n with N0 => [] | Npos p => positive_bits p end.

Local Lemma decode_positive p : digit_value (positive_bits p) = Pos.to_nat p.
Proof.
  induction p as [p ih|p ih|]; [rewrite Pos2Nat.inj_xI|rewrite Pos2Nat.inj_xO|reflexivity];
    cbn [positive_bits digit_value]; now rewrite ih.
Qed.

Theorem decode_bits n : digit_value (bits n) = n.
Proof.
  unfold bits. rewrite <- (Nat2N.id n) at 2. destruct (N.of_nat n); [reflexivity|apply decode_positive].
Qed.

Theorem binary_width n (positive_index : (0<n)%nat) :
  (2 ^ length (bits n) <= 2*n)%nat /\
  (n < 2 ^ length (bits n))%nat.
Proof.
  pose proof (digit_value_bound (bits n)) as upper. rewrite decode_bits in upper.
  assert (lower : (2 ^ length (bits n) <= 2*n)%nat).
  { unfold bits. pose proof (Nat2N.id n) as eqn.
    destruct (N.of_nat n) as [|p]; [cbn in eqn; lia|].
    cbn in eqn. subst n.
    change (2 ^ length (positive_bits p) <= 2 * Pos.to_nat p)%nat.
    clear upper positive_index. induction p as [p ih|p ih|].
    - rewrite Pos2Nat.inj_xI. cbn [positive_bits length]. rewrite Nat.pow_succ_r'. lia.
    - rewrite Pos2Nat.inj_xO. cbn [positive_bits length]. rewrite Nat.pow_succ_r'. lia.
    - cbn; lia. }
  lia.
Qed.

Fixpoint binary_power (x : pair) (bs : list bool) : pair :=
  match bs with
  | [] => (1,0)
  | b :: rest =>
      let half := binary_power x rest in
      let square := mul half half in
      if b then mul square x else square
  end.

Theorem binary_power_correct x bs : binary_power x bs = power x (digit_value bs).
Proof.
  induction bs as [|b rest ih]; [reflexivity|].
  destruct b; cbn [binary_power digit_value]; rewrite ih; symmetry; [apply power_odd|apply power_double].
Qed.

Definition fast_power (x : pair) n := binary_power x (bits n).
Theorem fast_power_correct x n : fast_power x n = power x n.
Proof. unfold fast_power. now rewrite binary_power_correct, decode_bits. Qed.

Definition fast_fib_pair n : pair :=
  let z := fast_power (0,1) n in (snd z, fst z + snd z).
Theorem fast_fib_pair_correct n : fast_fib_pair n = (fib n, fib (S n)).
Proof.
  unfold fast_fib_pair. rewrite fast_power_correct, <- phi_power. cbn [power].
  coordinates.
Qed.

Theorem fib_hundred : (fib 100, fib 101) = (354224848179261915075,573147844013817084101).
Proof. rewrite <- (fast_fib_pair_correct 100). reflexivity. Qed.

Theorem phi_coefficient n : snd (power (0,1) n) = fib n.
Proof. destruct n; [reflexivity|now rewrite phi_power]. Qed.
Theorem phi_norm_sign n : norm (power (0,1) n) = (-1)^Z.of_nat n.
Proof. now rewrite norm_power. Qed.
Theorem phi_trace_identity n : trace (power (0,1) n)^2-5*(fib n)^2 = 4*(-1)^Z.of_nat n.
Proof.
  pose proof (discriminant (power (0,1) n)) as h. rewrite phi_norm_sign, phi_coefficient in h. lia.
Qed.
Local Lemma signs n : (-1)^Z.of_nat n=1 \/ (-1)^Z.of_nat n= -1.
Proof.
  induction n as [|n ih]; [left; reflexivity|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. destruct ih; lia.
Qed.
Theorem phi_coordinates n :
  0<=fst (power (0,1) n) /\ 0<=snd (power (0,1) n) /\ 0<fst (power (0,1) n)+snd (power (0,1) n).
Proof.
  induction n as [|n ih]; [cbn; lia|]. cbn [power]. unfold mul. cbn [fst snd]. lia.
Qed.

Definition height (z : pair) := fst z+2*snd z.
Local Lemma height_step n : height (power (0,1) n) < height (power (0,1) (S n)).
Proof. pose proof (phi_coordinates n). cbn [power]. unfold height, mul. cbn [fst snd]. lia. Qed.
Theorem phi_height_strict m n : (m<n)%nat -> height (power (0,1) m) < height (power (0,1) n).
Proof. induction 1; [apply height_step|eapply Z.lt_trans; [eassumption|apply height_step]]. Qed.

Theorem golden_descent a b (ha : 0<=a) (hb : 0<b) (unit : norm (a,b)=1 \/ norm (a,b)= -1) :
  0<=b-a /\ height (b-a,a) < height (a,b) /\ norm (b-a,a)= -norm (a,b) /\ mul (b-a,a) (0,1)=(a,b).
Proof.
  assert (le : a<=b).
  { destruct (Z_le_gt_dec a b); [assumption|]. unfold norm in unit. cbn [fst snd] in unit.
    assert (0<(a-b)*(a+b)) by (apply Z.mul_pos_pos; lia).
    assert (0<a*b) by (apply Z.mul_pos_pos; lia). destruct unit; nia. }
  unfold height, norm, mul. cbn [fst snd]. repeat split; try lia; first [ring|f_equal; ring].
Qed.

Local Lemma reach_unit k : forall a b, 0<=a -> 0<=b -> Z.to_nat (height (a,b))=k ->
  (norm (a,b)=1 \/ norm (a,b)= -1) -> exists n, power (0,1) n=(a,b).
Proof.
  induction k using lt_wf_ind. intros a b ha hb hk unit.
  destruct (Z.eq_dec b 0) as [z|nz].
  - subst b. unfold norm in unit. cbn [fst snd] in unit.
    assert (a=1) by (destruct unit; nia). subst a. exists O. reflexivity.
  - destruct (golden_descent a b ha ltac:(lia) unit) as [pos [smaller [flip back]]].
    assert (lo : 0<=height (b-a,a)) by (unfold height; cbn [fst snd]; lia).
    destruct (H (Z.to_nat (height (b-a,a))) ltac:(lia) (b-a) a pos ha eq_refl ltac:(lia)) as [n hn].
    exists (S n). cbn [power]. now rewrite hn.
Qed.
Theorem golden_units a b :
  (0<=a /\ 0<=b /\ (norm (a,b)=1 \/ norm (a,b)= -1)) <-> exists! n, power (0,1) n=(a,b).
Proof.
  split.
  - intros [ha [hb unit]]. destruct (reach_unit _ a b ha hb eq_refl unit) as [n hn].
    exists n; split; [exact hn|]. intros m hm. destruct (Nat.lt_trichotomy m n) as [lt|[eq|gt]]; [|lia|].
    + pose proof (phi_height_strict _ _ lt) as h. rewrite hn, hm in h. lia.
    + pose proof (phi_height_strict _ _ gt) as h. rewrite hn, hm in h. lia.
  - intros [n [hn _]]. pose proof (phi_coordinates n) as pos. pose proof (phi_norm_sign n) as h.
    rewrite hn in pos,h. cbn [fst snd] in pos. pose proof (signs n). lia.
Qed.

Local Lemma square_parity z : z^2 mod 2=z mod 2.
Proof.
  replace (z^2) with (z*z) by ring. rewrite Z.mul_mod by lia.
  pose proof (Z.mod_pos_bound z 2 ltac:(lia)).
  destruct (Z.eq_dec (z mod 2) 0) as [h|h]; [rewrite h|replace (z mod 2) with 1 by lia]; reflexivity.
Qed.

Theorem trace_lift x y (hx : 0<=x) (hy : 0<=y) (h : y^2-5*x^2=4 \/ y^2-5*x^2= -4) :
  exists a, 0<=a /\ y=2*a+x /\ (norm (a,x)=1 \/ norm (a,x)= -1).
Proof.
  assert (same : y mod 2=x mod 2).
  { rewrite <- (square_parity y), <- (square_parity x).
    pose proof (Z.div_mod (y^2) 2 ltac:(lia)). pose proof (Z.div_mod (x^2) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (y^2) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (x^2) 2 ltac:(lia)).
    lia. }
  assert (le : x<=y).
  { destruct (Z_le_gt_dec x y); [assumption|].
    assert (0<(x-y)*(x+y)) by (apply Z.mul_pos_pos; lia). destruct h; nia. }
  set (a := y/2-x/2). assert (eqn : y=2*a+x).
  { unfold a. pose proof (Z.div_mod x 2 ltac:(lia)). pose proof (Z.div_mod y 2 ltac:(lia)). lia. }
  exists a. pose proof (discriminant (a,x)) as disc. unfold trace in disc. cbn [fst snd] in disc.
  rewrite <- eqn in disc. lia.
Qed.

Theorem square_witness_classification x y (hx : 0<=x) (hy : 0<=y) :
  (y^2-5*x^2=4 \/ y^2-5*x^2= -4) <-> exists n, fib n=x /\ trace (power (0,1) n)=y.
Proof.
  split.
  - intro h. destruct (trace_lift _ _ hx hy h) as [a [ha [eqn unit]]].
    assert (pos : 0<=a /\ 0<=x /\ (norm (a,x)=1 \/ norm (a,x)= -1)) by tauto.
    apply golden_units in pos. destruct pos as [n [hn _]]. exists n.
    rewrite <- phi_coefficient, hn. unfold trace. cbn [fst snd]. lia.
  - intros [n [<- <-]]. rewrite phi_trace_identity. pose proof (signs n). lia.
Qed.

Local Lemma square_abs z : (Z.abs z)^2=z^2.
Proof. destruct (Z.abs_spec z) as [[_ h]|[_ h]]; rewrite h; ring. Qed.
Theorem fibonacci_square_test x (hx : 0<=x) :
  (exists n, fib n=x) <-> exists y, y^2=5*x^2+4 \/ y^2=5*x^2-4.
Proof.
  split.
  - intros [n <-]. exists (trace (power (0,1) n)). pose proof (phi_trace_identity n).
    pose proof (signs n). lia.
  - intros [y h]. assert (test : (Z.abs y)^2-5*x^2=4 \/ (Z.abs y)^2-5*x^2= -4) by (rewrite square_abs; lia).
    apply (square_witness_classification x (Z.abs y) hx (Z.abs_nonneg y)) in test. firstorder.
Qed.

Theorem square_tests_overlap x (hx : 0<=x) :
  ((exists u, u^2=5*x^2+4) /\ (exists v, v^2=5*x^2-4)) <-> x=1.
Proof.
  split; [|intros ->; split; [exists 3|exists 1]; reflexivity].
  intros [[u hu] [v hv]]. pose proof (square_abs u). pose proof (square_abs v).
  pose proof (Z.abs_nonneg u). pose proof (Z.abs_nonneg v).
  destruct (Z.eq_dec x 1); [assumption|].
  assert (two : 2<=x) by nia.
  assert (four : 4<=Z.abs v).
  { destruct (Z_le_gt_dec 4 (Z.abs v)); [assumption|].
    assert (0<=(3-Z.abs v)*(3+Z.abs v)) by (apply Z.mul_nonneg_nonneg; lia). nia. }
  assert (lt : Z.abs v < Z.abs u).
  { destruct (Z_lt_ge_dec (Z.abs v) (Z.abs u)); [assumption|].
    assert (0<=(Z.abs v-Z.abs u)*(Z.abs v+Z.abs u)) by (apply Z.mul_nonneg_nonneg; lia). nia. }
  assert (0<=(Z.abs u-Z.abs v-1)*(Z.abs u+Z.abs v+1)) by (apply Z.mul_nonneg_nonneg; lia). nia.
Qed.

Definition square_check z := Z.eqb (Z.sqrt z * Z.sqrt z) z.
Theorem square_check_spec z : square_check z=true <-> exists y, y^2=z.
Proof.
  unfold square_check. rewrite Z.eqb_eq. split.
  - intro h. exists (Z.sqrt z). nia.
  - intros [y <-]. rewrite <- square_abs.
    replace ((Z.abs y)^2) with (Z.abs y * Z.abs y) by ring.
    now rewrite Z.sqrt_square by apply Z.abs_nonneg.
Qed.
Definition fibonacci_check x := andb (0 <=? x) (orb (square_check (5*x^2+4)) (square_check (5*x^2-4))).
Theorem fibonacci_check_spec x : fibonacci_check x=true <-> exists n, fib n=x.
Proof.
  unfold fibonacci_check. rewrite Bool.andb_true_iff, Bool.orb_true_iff, Z.leb_le, !square_check_spec.
  split.
  - intros [hx h]. apply (fibonacci_square_test x hx). firstorder.
  - intros [n <-]. assert (hx : 0<=fib n).
    { rewrite <- phi_coefficient. apply (phi_coordinates n). }
    split; [exact hx|]. pose proof (proj1 (fibonacci_square_test (fib n) hx) (ex_intro _ n eq_refl)) as h.
    firstorder.
Qed.
Theorem square_check_example : fibonacci_check 144=true /\ fibonacci_check 145=false.
Proof. split; reflexivity. Qed.

Fixpoint lucas (n : nat) : Z :=
  match n with O => 2 | S j => match j with O => 1 | S i => lucas i+lucas j end end.
Theorem trace_lucas n : trace (power (0,1) n)=lucas n.
Proof.
  assert (both : forall j, trace (power (0,1) j)=lucas j /\ trace (power (0,1) (S j))=lucas (S j)).
  { intro j. induction j as [|j [first second]]; [split; reflexivity|].
    split; [exact second|].
    change (trace (power (0,1) (S(S j))) = lucas j + lucas (S j)).
    rewrite <- first, <- second. cbn [power]. unfold trace, mul. cbn [fst snd]. ring. }
  apply both.
Qed.
Theorem lucas_fib_classification x y (hx : 0<=x) (hy : 0<=y) :
  (y^2-5*x^2=4 \/ y^2-5*x^2= -4) <-> exists n, fib n=x /\ lucas n=y.
Proof.
  rewrite square_witness_classification by assumption. split; intros [n [h k]]; exists n; split;
    try assumption; now rewrite <- (trace_lucas n) in *.
Qed.

Definition companion_square y := y^2 / 5 + (if y^2 mod 5 =? 1 then 1 else 0).
Theorem lucas_companion_test x y (hx : 0<=x) (hy : 0<=y) :
    (exists n, fib n=x /\ lucas n=y) <->
    (y^2 mod 5=1 \/ y^2 mod 5=4) /\ x^2=companion_square y.
Proof.
  rewrite <- lucas_fib_classification by assumption. unfold companion_square.
  pose proof (Z.div_mod (y^2) 5 ltac:(lia)).
  pose proof (Z.mod_pos_bound (y^2) 5 ltac:(lia)).
  destruct (Z.eqb_spec (y^2 mod 5) 1); lia.
Qed.

Local Lemma golden_nonnegative n : 0<=fib n /\ 0<=lucas n.
Proof.
  rewrite <- phi_coefficient, <- trace_lucas. unfold trace.
  pose proof (phi_coordinates n); lia.
Qed.

Theorem lucas_companion_unique m n (same : lucas m=lucas n) : fib m=fib n.
Proof.
  assert (atIndex : forall j, (fib j)^2=companion_square (lucas j)).
  { intro j. destruct (golden_nonnegative j) as [hx hy].
    apply (proj1 (lucas_companion_test _ _ hx hy)); now exists j. }
  pose proof (atIndex m) as sq. rewrite same, <- (atIndex n) in sq.
  pose proof (golden_nonnegative m). pose proof (golden_nonnegative n); nia.
Qed.

Theorem lucas_index_unique m n (same : lucas m=lucas n) : m=n.
Proof.
  pose proof (lucas_companion_unique _ _ same) as coords.
  rewrite <- !phi_coefficient in coords. rewrite <- !trace_lucas in same.
  unfold trace in same.
  destruct (Nat.lt_trichotomy m n) as [lt|[eq|gt]]; [|exact eq|];
    [pose proof (phi_height_strict _ _ lt)|pose proof (phi_height_strict _ _ gt)];
    unfold height in *; lia.
Qed.

Definition lucas_check y := ((0 <=? y) && ((y^2 mod 5 =? 1) || (y^2 mod 5 =? 4)) &&
  square_check (companion_square y))%bool.
Theorem lucas_check_spec y : lucas_check y=true <-> exists n, lucas n=y.
Proof.
  unfold lucas_check. rewrite !Bool.andb_true_iff, Bool.orb_true_iff, Z.leb_le, !Z.eqb_eq, square_check_spec.
  split.
  - intros [[hy rem] [z sq]].
    destruct (proj2 (lucas_companion_test (Z.abs z) y (Z.abs_nonneg _) hy)
      (Logic.conj rem (eq_trans (square_abs z) sq))) as [n [_ same]]. now exists n.
  - intros [n <-]. destruct (golden_nonnegative n) as [hx hy].
    destruct (proj1 (lucas_companion_test _ _ hx hy) (ex_intro _ n (Logic.conj eq_refl eq_refl))) as [r sq].
    split; [tauto|now exists (fib n)].
Qed.

Theorem lucas_check_example : lucas_check 123=true /\ companion_square 123=55^2 /\ lucas_check 124=false.
Proof. repeat split; reflexivity. Qed.
