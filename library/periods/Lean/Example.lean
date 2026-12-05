import Mathlib

namespace FibonacciPeriods

def orbit {α : Type*} (f : α → α) (x : α) : ℕ → α
  | 0 => x
  | n+1 => f (orbit f x n)

theorem orbit_add {α : Type*} (f : α → α) (x : α) (m n : ℕ) :
    orbit f x (m+n) = orbit f (orbit f x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem return_shift {α : Type*} (f : α → α) (x : α) (p n : ℕ)
    (h : orbit f x p = x) : orbit f x (p+n) = orbit f x n := by
  rw [orbit_add, h]

theorem return_multiple {α : Type*} (f : α → α) (x : α) (p k : ℕ)
    (h : orbit f x p = x) : orbit f x (p*k) = x := by
  induction k with
  | zero => simp [orbit]
  | succ k ih => rw [Nat.mul_succ, orbit_add, ih, h]

theorem reduce_index {α : Type*} (f : α → α) (x : α) (p n : ℕ)
    (h : orbit f x p = x) : orbit f x n = orbit f x (n%p) := by
  calc orbit f x n = orbit f x (p*(n/p) + n%p) := by rw [Nat.add_comm, Nat.mod_add_div]
       _ = orbit f x (n%p) := by rw [orbit_add, return_multiple f x p _ h]

abbrev Pair := ℕ × ℕ
def next (x : Pair) : Pair := (x.2, x.1+x.2)
def residue (d : ℕ) (x : Pair) : Pair := (x.1%d, x.2%d)
def step (d : ℕ) (x : Pair) : Pair := residue d (next x)

theorem residue_orbit (d n : ℕ) (x : Pair) :
    residue d (orbit next x n) = orbit (step d) (residue d x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change residue d (next (orbit next x n)) = step d (orbit (step d) (residue d x) n)
    rw [← ih]
    simp [step, residue, next, Nat.add_mod_mod, Nat.mod_add_mod]

theorem fib_pair (n : ℕ) : orbit next (0,1) n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => decide
  | succ n ih => simp [orbit, ih, next, Nat.fib_add_two]

theorem fib_period (d p n : ℕ)
    (h : orbit (step d) (residue d (0,1)) p = residue d (0,1)) :
    Nat.fib n % d = Nat.fib (n%p) % d := by
  have eq := reduce_index (step d) (residue d (0,1)) p n h
  rw [← residue_orbit, ← residue_orbit, fib_pair, fib_pair] at eq
  exact congrArg Prod.fst eq

theorem fib_mod_two (n : ℕ) : Nat.fib n % 2 = Nat.fib (n%3) % 2 :=
  fib_period 2 3 n (by decide)
theorem fib_mod_five (n : ℕ) : Nat.fib n % 5 = Nat.fib (n%20) % 5 :=
  fib_period 5 20 n (by decide)
theorem fib_last_digit (n : ℕ) : Nat.fib n % 10 = Nat.fib (n%60) % 10 :=
  fib_period 10 60 n (by decide)
theorem fib_even_iff (n : ℕ) : Nat.fib n % 2 = 0 ↔ n%3 = 0 := by
  rw [fib_mod_two]
  have h := Nat.mod_lt n (by decide : 0 < 3)
  generalize n%3 = r at *
  interval_cases r <;> decide
theorem fib_five_iff (n : ℕ) : Nat.fib n % 5 = 0 ↔ n%5 = 0 := by
  have foldIndex : n%20%5 = n%5 := Nat.mod_mod_of_dvd _ (by decide)
  rw [fib_mod_five, ← foldIndex]
  have h := Nat.mod_lt n (by decide : 0 < 20)
  generalize n%20 = r at *
  interval_cases r <;> decide

section FiniteReturns
open Function

private def pairStep {d : ℕ} (x : ZMod d × ZMod d) : ZMod d × ZMod d := (x.2, x.1+x.2)
private def values {d : ℕ} (x : ZMod d × ZMod d) : Pair := (x.1.val, x.2.val)

private theorem injective_pairStep (d : ℕ) : Injective (@pairStep d) := by
  intro ⟨a,b⟩ ⟨c,e⟩ h
  change (b, a+b) = (e, c+e) at h
  obtain ⟨rfl, hs⟩ := Prod.mk.inj h
  exact Prod.ext (add_right_cancel hs) rfl

private theorem values_iterate (d n : ℕ) [NeZero d] (x : ZMod d × ZMod d) :
    values ((@pairStep d)^[n] x) = orbit (step d) (values x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', orbit, ← ih]
    simp [values, pairStep, step, residue, next, ZMod.val_add, Nat.mod_eq_of_lt (ZMod.val_lt _)]

theorem bounded_pair_return (d : ℕ) (positive : 0 < d) (x : Pair) :
    ∃ p, 0 < p ∧ p ≤ d*d ∧ orbit (step d) (residue d x) p = residue d x := by
  let : NeZero d := ⟨Nat.ne_of_gt positive⟩
  let y : ZMod d × ZMod d := (x.1, x.2)
  let p := minimalPeriod (@pairStep d) y
  have periodic := (injective_pairStep d).mem_periodicPts y
  have bound : p ≤ Fintype.card (ZMod d × ZMod d) := minimalPeriod_le_card
  have eq : (@pairStep d)^[p] y = y := isPeriodicPt_minimalPeriod _ _
  have mapped := congrArg values eq
  rw [values_iterate] at mapped
  refine ⟨p, minimalPeriod_pos_of_mem_periodicPts periodic, by simpa using bound, ?_⟩
  simpa [y, values, ZMod.val_natCast, residue] using mapped

theorem positive_return (d : ℕ) (positive : 0 < d) :
    ∃ p, 0 < p ∧ p ≤ d*d ∧ d ∣ Nat.fib p := by
  obtain ⟨p,hp,bound,ret⟩ := bounded_pair_return d positive (0,1)
  rw [← residue_orbit, fib_pair] at ret
  exact ⟨p, hp, bound, Nat.dvd_of_mod_eq_zero (by simpa [residue] using congrArg Prod.fst ret)⟩

theorem bounded_index_reduction (d : ℕ) (positive : 0 < d) :
    ∃ p, 0 < p ∧ p ≤ d*d ∧ ∀ n, Nat.fib n % d = Nat.fib (n%p) % d := by
  obtain ⟨p,hp,bound,ret⟩ := bounded_pair_return d positive (0,1)
  exact ⟨p, hp, bound, fun n => fib_period d p n ret⟩

theorem bounded_first_hit (d : ℕ) (positive : 0 < d) :
    ∃ r, 0 < r ∧ r ≤ d*d ∧ d ∣ Nat.fib r ∧ ∀ k, 0 < k → d ∣ Nat.fib k → r ≤ k := by
  obtain ⟨p,hp,bound,hit⟩ := positive_return d positive
  have hits : ∃ k, 0 < k ∧ d ∣ Nat.fib k := ⟨p, hp, hit⟩
  exact ⟨Nat.find hits, (Nat.find_spec hits).1, (Nat.find_min' hits ⟨hp,hit⟩).trans bound,
    (Nat.find_spec hits).2, fun _ hk hd => Nat.find_min' hits ⟨hk,hd⟩⟩

theorem return_iff_multiple {α : Type*} (f : α → α) (x : α) (p : ℕ)
    (positive : 0 < p) (hit : orbit f x p = x)
    (least : ∀ k, 0 < k → orbit f x k = x → p ≤ k) (n : ℕ) :
    orbit f x n = x ↔ p ∣ n := by
  constructor
  · intro h
    rw [reduce_index f x p n hit] at h
    apply Nat.dvd_of_mod_eq_zero
    by_contra nz
    exact (Nat.not_le_of_lt (Nat.mod_lt n positive)) (least _ (Nat.pos_of_ne_zero nz) h)
  · rintro ⟨k, rfl⟩
    exact return_multiple f x p k hit

theorem bounded_exact_period (d : ℕ) (positive : 0 < d) (x : Pair) :
    ∃ p, 0 < p ∧ p ≤ d*d ∧ ∀ n, orbit (step d) (residue d x) n = residue d x ↔ p ∣ n := by
  obtain ⟨q,hq,bound,ret⟩ := bounded_pair_return d positive x
  have returns : ∃ k, 0 < k ∧ orbit (step d) (residue d x) k = residue d x := ⟨q,hq,ret⟩
  obtain ⟨hp,hit⟩ := Nat.find_spec returns
  refine ⟨Nat.find returns, hp, (Nat.find_min' returns ⟨hq,ret⟩).trans bound, ?_⟩
  exact return_iff_multiple _ _ _ hp hit (fun _ hk h => Nat.find_min' returns ⟨hk,h⟩)

end FiniteReturns
/-- Return to the reduced starting pair after n steps. -/
def Returns (d : ℕ) (x : Pair) (n : ℕ) : Prop := orbit (step d) (residue d x) n = residue d x

def ExactPeriod (d : ℕ) (x : Pair) (p : ℕ) : Prop :=
  0 < p ∧ ∀ n, Returns d x n ↔ p ∣ n

instance (d : ℕ) (x : Pair) (n : ℕ) : Decidable (Returns d x n) := by
  unfold Returns
  infer_instance

private theorem returns_coords (d : ℕ) (x : Pair) (n : ℕ) : Returns d x n ↔
    (orbit next x n).1 ≡ x.1 [MOD d] ∧ (orbit next x n).2 ≡ x.2 [MOD d] := by
  unfold Returns
  rw [← residue_orbit]
  simp only [residue, Prod.mk.injEq, Nat.ModEq]

theorem return_project {a b : ℕ} (ab : a ∣ b) (x : Pair) (n : ℕ) :
    Returns b x n → Returns a x n := by
  simp only [returns_coords]
  exact fun ⟨u,v⟩ => ⟨u.of_dvd ab, v.of_dvd ab⟩

theorem return_lcm (a b : ℕ) (x : Pair) (n : ℕ) :
    Returns (a.lcm b) x n ↔ Returns a x n ∧ Returns b x n := by
  constructor
  · intro h
    exact ⟨return_project (Nat.dvd_lcm_left a b) x n h, return_project (Nat.dvd_lcm_right a b) x n h⟩
  · simp only [returns_coords]
    exact fun ⟨⟨a₁,a₂⟩,b₁,b₂⟩ => ⟨Nat.mod_lcm a₁ b₁, Nat.mod_lcm a₂ b₂⟩

theorem exact_period_unique {d p q : ℕ} {x : Pair} (hp : ExactPeriod d x p)
    (hq : ExactPeriod d x q) : p = q := by
  exact Nat.dvd_antisymm ((hp.2 q).mp ((hq.2 q).mpr (dvd_refl _)))
    ((hq.2 p).mp ((hp.2 p).mpr (dvd_refl _)))

theorem exact_period_mono {a b p q : ℕ} {x : Pair} (ab : a ∣ b)
    (hp : ExactPeriod a x p) (hq : ExactPeriod b x q) : p ∣ q :=
  (hp.2 q).mp (return_project ab x q ((hq.2 q).mpr (dvd_refl _)))

theorem exact_period_lcm {a b p q : ℕ} {x : Pair}
    (hp : ExactPeriod a x p) (hq : ExactPeriod b x q) :
    ExactPeriod (a.lcm b) x (p.lcm q) := by
  refine ⟨Nat.lcm_pos hp.1 hq.1, fun n => ?_⟩
  rw [return_lcm, hp.2, hq.2, Nat.lcm_dvd_iff]

theorem exact_period_certificate (d p : ℕ) (x : Pair) : ExactPeriod d x p ↔
    0 < p ∧ Returns d x p ∧ ∀ k ∈ Finset.Ico 1 p, ¬ Returns d x k := by
  constructor
  · rintro ⟨pos, hits⟩
    refine ⟨pos, (hits p).mpr (dvd_refl _), ?_⟩
    intro k hk hkret
    obtain ⟨lower,upper⟩ := Finset.mem_Ico.mp hk
    exact (Nat.not_le_of_lt upper) (Nat.le_of_dvd lower ((hits k).mp hkret))
  · rintro ⟨pos, hit, excluded⟩
    refine ⟨pos, return_iff_multiple _ _ _ pos hit ?_⟩
    intro k pk hk
    by_contra! early
    exact excluded k (Finset.mem_Ico.mpr ⟨pk,early⟩) hk

theorem pisano_two : ExactPeriod 2 (0,1) 3 := (exact_period_certificate ..).2 (by decide)
theorem pisano_three : ExactPeriod 3 (0,1) 8 := (exact_period_certificate ..).2 (by decide)
theorem pisano_four : ExactPeriod 4 (0,1) 6 := (exact_period_certificate ..).2 (by decide)
theorem pisano_five : ExactPeriod 5 (0,1) 20 := (exact_period_certificate ..).2 (by decide)
theorem pisano_six : ExactPeriod 6 (0,1) 24 := exact_period_lcm pisano_two pisano_three
theorem pisano_ten : ExactPeriod 10 (0,1) 60 := exact_period_lcm pisano_two pisano_five
theorem pisano_twelve : ExactPeriod 12 (0,1) 24 := exact_period_lcm pisano_four pisano_six

theorem orbit_commutes {α : Type*} (f g : α → α) (commute : ∀ y, f (g y) = g (f y))
    (x : α) (n : ℕ) : orbit f (g x) n = g (orbit f x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, orbit, ih, commute]

theorem return_advance_iff (d : ℕ) (x : Pair) (n : ℕ) :
    Returns d (next x) n ↔ Returns d x n := by
  rw [returns_coords, returns_coords, orbit_commutes next next (fun _ => rfl)]
  simp only [next]
  exact ⟨fun ⟨b, s⟩ => ⟨b.add_right_cancel s, b⟩, fun ⟨a, b⟩ => ⟨b, a.add b⟩⟩

theorem exact_period_advance (d : ℕ) (x : Pair) (p : ℕ) :
    ExactPeriod d (next x) p ↔ ExactPeriod d x p := by
  simp only [ExactPeriod, return_advance_iff]

/-- The linear map with columns x and next x. -/
def seedAction (x y : Pair) : Pair :=
  (x.1*y.1 + x.2*y.2, x.2*y.1 + (x.1+x.2)*y.2)

theorem seed_superposition (x y : Pair) (n : ℕ) :
    orbit next (seedAction x y) n = seedAction x (orbit next y n) := by
  apply orbit_commutes
  intro z
  apply Prod.ext <;> simp [seedAction, next] <;> ring

theorem return_seed_action (d : ℕ) (x y : Pair) (n : ℕ) (h : Returns d y n) :
    Returns d (seedAction x y) n := by
  obtain ⟨a,b⟩ := (returns_coords d y n).mp h
  rw [returns_coords, seed_superposition]
  exact ⟨(a.mul_left x.1).add (b.mul_left x.2), (a.mul_left x.2).add (b.mul_left (x.1+x.2))⟩

theorem fib_return_universal (d n : ℕ) : Returns d (0,1) n ↔ ∀ x, Returns d x n := by
  refine ⟨fun h x => (return_advance_iff d x n).mp ?_, fun h => h (0,1)⟩
  simpa [seedAction, next] using return_seed_action d x (0,1) n h

theorem seed_period_divides_pisano {d p q : ℕ} {x : Pair} (hp : ExactPeriod d (0,1) p)
    (hq : ExactPeriod d x q) : q ∣ p :=
  (hq.2 p).mp ((fib_return_universal d p).mp ((hp.2 p).mpr (dvd_refl p)) x)

theorem universal_return_times {d p : ℕ} (hp : ExactPeriod d (0,1) p) (n : ℕ) :
    (∀ x, Returns d x n) ↔ p ∣ n := (fib_return_universal d n).symm.trans (hp.2 n)

theorem lucas_decimal_period : ExactPeriod 10 (2,1) 12 := (exact_period_certificate ..).2 (by decide)


/-- Coordinates of the p-step map on the seed that acts as the identity. -/
theorem block_coefficients (d p : ℕ) (hd : 1<d) (hit : Returns d (0,1) p) :
    ∃ a b, orbit next (1,0) p = (1+d*a,d*b) := by
  obtain ⟨u,v⟩ := (returns_coords d (1,0) p).mp ((fib_return_universal d p).mp hit (1,0))
  generalize eq : orbit next (1,0) p = z at *
  obtain ⟨x,y⟩ := z
  change x%d=1%d at u
  change y%d=0%d at v
  rw [Nat.mod_eq_of_lt hd] at u
  simp at v
  exact ⟨x/d,y/d,Prod.ext (by simpa [u] using (Nat.mod_add_div x d).symm)
    (by simpa [v] using (Nat.mod_add_div y d).symm)⟩

theorem block_expansion (d p a b : ℕ) (block : orbit next (1,0) p=(1+d*a,d*b)) (k : ℕ) :
    ∃ r s : ℕ, orbit next (1,0) (p*k) = (1+k*d*a+d*d*r,k*d*b+d*d*s) := by
  induction k with
  | zero => exact ⟨0,0,by simp [orbit]⟩
  | succ k ih =>
    obtain ⟨r,s,eq⟩ := ih
    let x := (1+k*d*a+d*d*r,k*d*b+d*d*s)
    have id : seedAction x (1,0)=x := by simp [seedAction]
    rw [Nat.mul_succ, orbit_add,eq]
    change ∃ _ _, orbit next x p = _
    rw [← id,seed_superposition,block]
    refine ⟨r+a*(k*a+d*r)+b*(k*b+d*s),s+b*(k*a+d*r)+(a+b)*(k*b+d*s),?_⟩
    apply Prod.ext <;> simp only [x,seedAction] <;> ring

theorem return_lift (d t p : ℕ) (hd : 1<d) (factor : t ∣ d) (hit : Returns d (0,1) p) :
    Returns (d*t) (0,1) (p*t) := by
  obtain ⟨a,b,block⟩ := block_coefficients d p hd hit
  obtain ⟨r,s,eq⟩ := block_expansion d p a b block t
  obtain ⟨c,hc⟩ := factor
  apply (return_advance_iff (d*t) (1,0) (p*t)).mpr
  rw [returns_coords,eq]
  change (1+t*d*a+d*d*r)%(d*t)=1%(d*t) ∧ (t*d*b+d*d*s)%(d*t)=0%(d*t)
  have h1 : 1+t*d*a+d*d*r=1+(a+c*r)*(d*t) := by rw [hc]; ring
  have h2 : t*d*b+d*d*s=0+(b+c*s)*(d*t) := by rw [hc]; ring
  simp only [h1,h2,Nat.add_mul_mod_self_right,and_self]

theorem return_lift_power (d t p : ℕ) (hd : 1<d) (ht : 0<t) (factor : t ∣ d)
    (hit : Returns d (0,1) p) (j : ℕ) : Returns (d*t^j) (0,1) (p*t^j) := by
  induction j with
  | zero => simpa using hit
  | succ j ih =>
    have h : 1<d*t^j := lt_of_lt_of_le hd (Nat.le_mul_of_pos_right d (pow_pos ht j))
    simpa only [pow_succ,← Nat.mul_assoc] using return_lift _ t _ h (dvd_mul_of_dvd_left factor _) ih

theorem period_lift_bounds {d t p q : ℕ} (hd : 1<d) (factor : t ∣ d)
    (small : ExactPeriod d (0,1) p) (large : ExactPeriod (d*t) (0,1) q) :
    p ∣ q ∧ q ∣ p*t :=
  ⟨exact_period_mono (dvd_mul_right d t) small large,
    (large.2 _).mp (return_lift d t p hd factor ((small.2 p).mpr (dvd_refl p)))⟩

theorem prime_period_lift {d t p q : ℕ} (hd : 1<d) (prime : Nat.Prime t) (factor : t ∣ d)
    (small : ExactPeriod d (0,1) p) (large : ExactPeriod (d*t) (0,1) q) : q=p ∨ q=p*t := by
  obtain ⟨⟨k,hk⟩,upper⟩ := period_lift_bounds hd factor small large
  rw [hk] at upper
  obtain ⟨w,hw⟩ := upper
  have eq : t=k*w := Nat.eq_of_mul_eq_mul_left small.1 (by simpa [Nat.mul_assoc] using hw)
  rcases (Nat.dvd_prime prime).mp (show k ∣ t from ⟨w,eq⟩) with h | h <;> simp [hk,h]

theorem prime_lift_test {d t p : ℕ} (hd : 1<d) (prime : Nat.Prime t) (factor : t ∣ d)
    (small : ExactPeriod d (0,1) p) (miss : ¬ Returns (d*t) (0,1) p) :
    ExactPeriod (d*t) (0,1) (p*t) := by
  obtain ⟨q,hq,_,ret⟩ := bounded_exact_period (d*t) (Nat.mul_pos (by omega) prime.pos) (0,1)
  have large : ExactPeriod (d*t) (0,1) q := ⟨hq,ret⟩
  rcases prime_period_lift hd prime factor small large with h | h
  · exact False.elim (miss ((large.2 p).mpr (h ▸ dvd_refl p)))
  · simpa [h] using large

theorem pisano_eight : ExactPeriod 8 (0,1) 12 :=
  prime_lift_test (d:=4) (t:=2) (by decide) (by decide) (by decide) pisano_four (by decide)
theorem pisano_twenty_five : ExactPeriod 25 (0,1) 100 :=
  prime_lift_test (d:=5) (t:=5) (by decide) (by decide) (by decide) pisano_five (by decide)
theorem pisano_hundred : ExactPeriod 100 (0,1) 300 := exact_period_lcm pisano_four pisano_twenty_five

set_option maxRecDepth 4096 in
theorem pisano_one_twenty_five : ExactPeriod 125 (0,1) 500 :=
  prime_lift_test (d:=25) (t:=5) (by decide) (by decide) (by decide) pisano_twenty_five (by decide)
theorem pisano_thousand : ExactPeriod 1000 (0,1) 1500 := exact_period_lcm pisano_eight pisano_one_twenty_five

theorem decimal_power_return (j : ℕ) : Returns (1000*10^j) (0,1) (1500*10^j) :=
  return_lift_power 1000 10 1500 (by decide) (by decide) (by decide)
    ((pisano_thousand.2 1500).mpr (dvd_refl _)) j

theorem decimal_index_reduction (n j : ℕ) :
    Nat.fib n % (1000*10^j) = Nat.fib (n%(1500*10^j)) % (1000*10^j) :=
  fib_period _ _ n (decimal_power_return j)

theorem period_retained_iff {a b p : ℕ} (x : Pair) (factor : a ∣ b) (old : ExactPeriod a x p) :
    ExactPeriod b x p ↔ Returns b x p := by
  constructor
  · intro h
    exact (h.2 p).mpr (dvd_refl p)
  · intro hit
    refine ⟨old.1, fun n => ⟨fun hn => (old.2 n).mp (return_project factor x n hn), ?_⟩⟩
    rintro ⟨k,rfl⟩
    exact return_multiple _ _ p k hit

theorem prime_lift_decision {d t p : ℕ} (hd : 1<d) (prime : Nat.Prime t) (factor : t ∣ d)
    (old : ExactPeriod d (0,1) p) :
    ExactPeriod (d*t) (0,1) (if Returns (d*t) (0,1) p then p else p*t) := by
  split
  · rename_i hit
    exact (period_retained_iff (0,1) (dvd_mul_right d t) old).mpr hit
  · exact prime_lift_test hd prime factor old (by assumption)


def scalePair (s : ℕ) (x : Pair) : Pair := (s*x.1,s*x.2)

theorem scale_orbit (s : ℕ) (x : Pair) (n : ℕ) :
    orbit next (scalePair s x) n = scalePair s (orbit next x n) := by
  apply orbit_commutes
  intro y
  simp [scalePair,next,Nat.mul_add]

private def positiveCassini (n : ℕ) := Nat.fib (n+1)^2 = Nat.fib n*Nat.fib (n+2)+1
private def negativeCassini (n : ℕ) := Nat.fib n*Nat.fib (n+2) = Nat.fib (n+1)^2+1

private theorem cassini_flip (n : ℕ) : (positiveCassini n → negativeCassini (n+1)) ∧
    (negativeCassini n → positiveCassini (n+1)) := by
  unfold positiveCassini negativeCassini
  constructor <;> intro h <;> rw [@Nat.fib_add_two (n+1), @Nat.fib_add_two n] <;>
    rw [@Nat.fib_add_two n] at h <;> nlinarith

theorem cassini_even_odd (k : ℕ) :
    Nat.fib (2*k+1)^2 = Nat.fib (2*k)*Nat.fib (2*k+2)+1 ∧
    Nat.fib (2*k+1)*Nat.fib (2*k+3) = Nat.fib (2*k+2)^2+1 := by
  change positiveCassini (2*k) ∧ negativeCassini (2*k+1)
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    have a := (cassini_flip (2*k+1)).2 ih.2
    exact ⟨a,(cassini_flip (2*k+2)).1 a⟩

theorem cassini_unit (n : ℕ) :
    Nat.fib (n+1)^2 = Nat.fib n*Nat.fib (n+2)+1 ∨
    Nat.fib n*Nat.fib (n+2) = Nat.fib (n+1)^2+1 := by
  rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
  · left; subst n; simpa [two_mul] using (cassini_even_odd k).1
  · subst n; exact Or.inr (cassini_even_odd k).2

theorem zero_fourth_power (d r : ℕ) (hit : d ∣ Nat.fib r) :
    Nat.fib (r+1)^4 ≡ 1 [MOD d] := by
  let x := Nat.fib r * Nat.fib (r+2)
  let y := Nat.fib (r+1)
  have eq : y^4+x*x = 1+2*y^2*x := by
    rcases cassini_unit r with h | h
    · change y^2=x+1 at h
      calc y^4+x*x = (y^2)^2+x*x := by ring
           _ = 1+2*y^2*x := by rw [h]; ring
    · change x=y^2+1 at h
      rw [h]; ring
  have z : x ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hit _)
  have h := (Nat.ModEq.refl (y^4)).add (z.mul_right x)
  have j := (Nat.ModEq.refl 1).add (z.mul_left (2*y^2))
  rw [eq] at h
  simpa using h.symm.trans j

theorem zero_shift (d r n : ℕ) (hit : d ∣ Nat.fib r) :
    residue d (orbit next (0,1) (r+n)) = residue d (scalePair (Nat.fib (r+1)) (orbit next (0,1) n)) := by
  have start : residue d (orbit next (0,1) r) = residue d (scalePair (Nat.fib (r+1)) (0,1)) := by
    simp [fib_pair,residue,scalePair,Nat.mod_eq_zero_of_dvd hit]
  rw [orbit_add,← scale_orbit,residue_orbit d n _,residue_orbit d n _,start]

theorem zero_multiple_state (d r k : ℕ) (hit : d ∣ Nat.fib r) :
    residue d (orbit next (0,1) (r*k)) = residue d (0,Nat.fib (r+1)^k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,zero_shift d r _ hit]
    generalize hx : orbit next (0,1) (r*k) = pair at ih ⊢
    obtain ⟨u,v⟩ := pair
    change (u%d,v%d) = (0%d,Nat.fib (r+1)^k%d) at ih
    obtain ⟨h,j⟩ := Prod.mk.inj ih
    apply Prod.ext
    · simpa [residue,scalePair,Nat.ModEq] using (show u ≡ 0 [MOD d] from h).mul_left (Nat.fib (r+1))
    · simpa [residue,scalePair,pow_succ,Nat.mul_comm,Nat.ModEq] using
        (show v ≡ Nat.fib (r+1)^k [MOD d] from j).mul_left (Nat.fib (r+1))

theorem zero_block_return (d r k : ℕ) (hit : d ∣ Nat.fib r) :
    Returns d (0,1) (r*k) ↔ Nat.fib (r+1)^k ≡ 1 [MOD d] := by
  unfold Returns
  rw [← residue_orbit,zero_multiple_state d r k hit]
  simp [residue,Nat.ModEq]

theorem four_blocks_return (d r : ℕ) (hit : d ∣ Nat.fib r) : Returns d (0,1) (r*4) :=
  (zero_block_return d r 4 hit).mpr (zero_fourth_power d r hit)

def FirstHit (d r : ℕ) : Prop := 0<r ∧ d ∣ Nat.fib r ∧ ∀ k, 0<k → d ∣ Nat.fib k → r≤k

theorem rank_divides_return {d r p : ℕ} (first : FirstHit d r) (ret : Returns d (0,1) p) : r ∣ p := by
  obtain ⟨pos,hit,least⟩ := first
  apply Nat.dvd_of_mod_eq_zero
  by_contra nz
  let k := r-p%r
  have rem := Nat.mod_lt p pos
  have decomp := Nat.mod_add_div p r
  have eq : p+k=r*(p/r+1) := by dsimp [k]; rw [Nat.mul_add,Nat.mul_one]; omega
  have shift := return_shift (step d) (residue d (0,1)) p k ret
  rw [← residue_orbit,← residue_orbit,eq,zero_multiple_state d r _ hit,fib_pair] at shift
  have h : d ∣ Nat.fib k := Nat.dvd_of_mod_eq_zero (by simpa [residue] using (congrArg Prod.fst shift).symm)
  have lo := least k (by dsimp [k]; omega) h
  dsimp [k] at lo
  omega

theorem rank_period_options {d r p : ℕ} (first : FirstHit d r) (period : ExactPeriod d (0,1) p) :
    p=r ∨ p=r*2 ∨ p=r*4 := by
  obtain ⟨q,hq⟩ := rank_divides_return first ((period.2 p).mpr (dvd_refl p))
  have upper := (period.2 _).mp (four_blocks_return d r first.2.1)
  obtain ⟨w,hw⟩ := upper
  rw [hq,Nat.mul_assoc] at hw
  have h := Nat.eq_of_mul_eq_mul_left first.1 hw
  have dv : q ∣ 4 := ⟨w,h⟩
  have le := Nat.le_of_dvd (by decide : 0<4) dv
  have cases : q=1 ∨ q=2 ∨ q=4 := by
    interval_cases q <;> first | decide | contradiction
  rcases cases with h | h | h <;> simp [hq,h]

theorem rank_period_decision {d r p : ℕ} (first : FirstHit d r) (period : ExactPeriod d (0,1) p) :
    p = if Returns d (0,1) r then r else if Returns d (0,1) (r*2) then r*2 else r*4 := by
  have pos := first.1
  have opts := rank_period_options first period
  split_ifs with h j
  · have le := Nat.le_of_dvd pos ((period.2 r).mp h)
    omega
  · have le := Nat.le_of_dvd (by omega : 0<r*2) ((period.2 _).mp j)
    have ne : p≠r := fun eq => h ((period.2 _).mpr (eq ▸ dvd_refl _))
    omega
  · have ne : p≠r := fun eq => h ((period.2 _).mpr (eq ▸ dvd_refl _))
    have ne2 : p≠r*2 := fun eq => j ((period.2 _).mpr (eq ▸ dvd_refl _))
    omega


theorem period_from_rank {d r : ℕ} (hd : 0<d) (first : FirstHit d r) :
    ExactPeriod d (0,1) (if Returns d (0,1) r then r else if Returns d (0,1) (r*2) then r*2 else r*4) := by
  obtain ⟨p,hp,_,hs⟩ := bounded_exact_period d hd (0,1)
  have period : ExactPeriod d (0,1) p := ⟨hp,hs⟩
  rwa [← rank_period_decision first period]

theorem return_from_rank {d r : ℕ} (first : FirstHit d r) (n : ℕ) :
    Returns d (0,1) n ↔ r ∣ n ∧ Nat.fib (r+1)^(n/r) ≡ 1 [MOD d] := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := rank_divides_return first h
    rw [hk] at h ⊢
    exact ⟨dvd_mul_right _ _, by simpa [Nat.mul_div_cancel_left _ first.1] using
      (zero_block_return d r k first.2.1).mp h⟩
  · rintro ⟨⟨k,hk⟩,h⟩
    rw [hk,Nat.mul_div_cancel_left _ first.1] at h
    rw [hk]
    exact (zero_block_return d r k first.2.1).mpr h

theorem even_hit_double_return (d k : ℕ) (hit : d ∣ Nat.fib (2*k)) : Returns d (0,1) ((2*k)*2) := by
  apply (zero_block_return d (2*k) 2 hit).mpr
  rw [(cassini_even_odd k).1]
  have z := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hit (Nat.fib (2*k+2)))
  simpa using z.add_right 1

theorem odd_hit_double_obstruction (d k : ℕ) (hit : d ∣ Nat.fib (2*k+1))
    (ret : Returns d (0,1) ((2*k+1)*2)) : d ∣ 2 := by
  have one := (zero_block_return d (2*k+1) 2 hit).mp ret
  have z := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hit (Nat.fib (2*k+3)))
  rw [(cassini_even_odd k).2] at z
  exact Nat.modEq_zero_iff_dvd.mp ((one.add_right 1).symm.trans z)

theorem odd_rank_period {d k p : ℕ} (hd : 2<d) (first : FirstHit d (2*k+1))
    (period : ExactPeriod d (0,1) p) : p=(2*k+1)*4 := by
  have miss : ¬ Returns d (0,1) ((2*k+1)*2) := fun ret =>
    (Nat.not_le.mpr hd) (Nat.le_of_dvd (by decide) (odd_hit_double_obstruction d k first.2.1 ret))
  rcases rank_period_options first period with eq | eq | eq
  · exact False.elim (miss ((period.2 _).mpr (eq ▸ dvd_mul_right _ _)))
  · exact False.elim (miss ((period.2 _).mpr (eq ▸ dvd_refl _)))
  · exact eq


theorem period_from_multiplier {d r : ℕ} (hd : 0<d) (first : FirstHit d r) :
    ExactPeriod d (0,1) (if Nat.fib (r+1)%d=1%d then r
      else if Nat.fib (r+1)^2%d=1%d then r*2 else r*4) := by
  have one := zero_block_return d r 1 first.2.1
  simp only [Nat.mul_one,pow_one,Nat.ModEq] at one
  have two := zero_block_return d r 2 first.2.1
  simp only [Nat.ModEq] at two
  simpa only [one,two] using period_from_rank hd first

theorem bounded_rank_period (d : ℕ) (hd : 0<d) :
    ∃ r p : ℕ, FirstHit d r ∧ ExactPeriod d (0,1) p ∧
      r≤d*d ∧ p≤d*d ∧ (p=r ∨ p=r*2 ∨ p=r*4) := by
  obtain ⟨r,hr,rb,hit,least⟩ := bounded_first_hit d hd
  obtain ⟨p,hp,pb,hits⟩ := bounded_exact_period d hd (0,1)
  have first : FirstHit d r := ⟨hr,hit,least⟩
  have period : ExactPeriod d (0,1) p := ⟨hp,hits⟩
  exact ⟨r,p,first,period,rb,pb,rank_period_options first period⟩


private theorem scaled_congruence {d s a b : ℕ} (hd : 0<d) :
    s*a ≡ s*b [MOD d] ↔ a ≡ b [MOD d/d.gcd s] := by
  refine ⟨Nat.ModEq.cancel_left_div_gcd hd,fun h => ?_⟩
  have lift := (h.mul_left' (d.gcd s)).mul_left (s/d.gcd s)
  simpa only [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right d s),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d s)] using lift

theorem return_scaled_seed {d : ℕ} (hd : 0<d) (s : ℕ) (x : Pair) (n : ℕ) :
    Returns d (scalePair s x) n ↔ Returns (d/d.gcd s) x n := by
  rw [returns_coords,returns_coords,scale_orbit]
  simp only [scalePair,scaled_congruence hd]

theorem exact_period_scaled_seed {d : ℕ} (hd : 0<d) (s : ℕ) (x : Pair) (p : ℕ) :
    ExactPeriod d (scalePair s x) p ↔ ExactPeriod (d/d.gcd s) x p := by
  simp only [ExactPeriod,return_scaled_seed hd]

theorem exact_period_scaled_fibonacci {d : ℕ} (hd : 0<d) (s p : ℕ) :
    ExactPeriod d (0,s) p ↔ ExactPeriod (d/d.gcd s) (0,1) p := by
  simpa [scalePair] using exact_period_scaled_seed hd s (0,1) p

theorem exact_period_primitive_seed {d a b : ℕ} (hd : 0<d) (p : ℕ) :
    ExactPeriod d (a,b) p ↔
    ExactPeriod (d/d.gcd (a.gcd b)) (a/(a.gcd b),b/(a.gcd b)) p := by
  simpa [scalePair, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)] using
    exact_period_scaled_seed hd (a.gcd b) (a/(a.gcd b),b/(a.gcd b)) p

theorem scaled_fibonacci_period_spectrum {d : ℕ} (hd : 0<d) (p : ℕ) :
    (∃ s, ExactPeriod d (0,s) p) ↔ ∃ m, m ∣ d ∧ ExactPeriod m (0,1) p := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d s),(exact_period_scaled_fibonacci hd s p).mp h⟩
  · rintro ⟨m,⟨s,rfl⟩,h⟩
    have hs : 0<s := Nat.pos_of_mul_pos_left hd
    refine ⟨s,(exact_period_scaled_fibonacci hd s p).mpr ?_⟩
    simpa [Nat.gcd_eq_right (dvd_mul_left s m),Nat.mul_div_cancel _ hs] using h


theorem lucas_return_reduced {d n : ℕ} (hd : 0<d) (h : Returns d (2,1) n) :
    Returns (d/d.gcd 5) (0,1) n := by
  have twice := return_seed_action d (2,1) (2,1) n h
  have scaled := (return_advance_iff d (scalePair 5 (0,1)) n).mp (by exact twice)
  exact (return_scaled_seed hd 5 (0,1) n).mp scaled

theorem lucas_return_coprime_five {d : ℕ} (hd : 0<d) (cop : d.Coprime 5) (n : ℕ) :
    Returns d (2,1) n ↔ Returns d (0,1) n := by
  constructor
  · intro h
    simpa [cop.gcd_eq_one] using lucas_return_reduced hd h
  · intro h
    exact (fib_return_universal d n).mp h (2,1)

theorem lucas_period_coprime_five {d : ℕ} (hd : 0<d) (cop : d.Coprime 5) (p : ℕ) :
    ExactPeriod d (2,1) p ↔ ExactPeriod d (0,1) p := by
  simp only [ExactPeriod,lucas_return_coprime_five hd cop]

theorem lucas_period_bounds {d p q t : ℕ} (hd : 0<d)
    (small : ExactPeriod (d/d.gcd 5) (0,1) p) (luc : ExactPeriod d (2,1) q)
    (large : ExactPeriod d (0,1) t) : p ∣ q ∧ q ∣ t := by
  exact ⟨(small.2 q).mp (lucas_return_reduced hd ((luc.2 q).mpr (dvd_refl _))),
    seed_period_divides_pisano large luc⟩

theorem lucas_period_five : ExactPeriod 5 (2,1) 4 :=
  (exact_period_certificate ..).2 (by decide)

def seedSum (x y : Pair) : Pair := (x.1+y.1,x.2+y.2)

theorem seed_sum_orbit (x y : Pair) (n : ℕ) :
    orbit next (seedSum x y) n = seedSum (orbit next x n) (orbit next y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit,orbit,orbit,ih]
    apply Prod.ext <;> simp [seedSum,next]
    omega

theorem return_seed_sum_cancel {d n : ℕ} (x y : Pair) (hy : Returns d y n) :
    Returns d (seedSum x y) n ↔ Returns d x n := by
  rw [returns_coords,returns_coords,seed_sum_orbit]
  obtain ⟨h₁,h₂⟩ := (returns_coords ..).mp hy
  exact and_congr (Nat.ModEq.add_iff_right h₁) (Nat.ModEq.add_iff_right h₂)

/-- Absolute determinant of the matrix with columns (a,b) and (b,a+b). -/
def seedDet (a b : ℕ) := a*(a+b)-b*b + (b*b-a*(a+b))

theorem seed_determinant_advance (a b : ℕ) : seedDet b (a+b) = seedDet a b := by
  unfold seedDet
  have eq : b*(b+(a+b)) + a*(a+b) = (a+b)*(a+b)+b*b := by ring
  omega

theorem seed_determinant_orbit (x : Pair) (n : ℕ) :
    seedDet (orbit next x n).1 (orbit next x n).2 = seedDet x.1 x.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit]; exact (seed_determinant_advance ..).trans ih

private theorem seed_gap {d n u v z : ℕ} (le : u≤v) (hu : Returns d (u,z) n)
    (hv : Returns d (v,z) n) : Returns d (v-u,0) n := by
  apply (return_seed_sum_cancel (v-u,0) (u,z) hu).mp
  simpa [seedSum,Nat.sub_add_cancel le] using hv

theorem seed_return_reduced {d a b n : ℕ} (hd : 0<d) (hit : Returns d (a,b) n) :
    Returns (d/d.gcd (seedDet a b)) (0,1) n := by
  have left : Returns d ((a+b)*a,(a+b)*b) n := by
    simpa [seedAction] using return_seed_action d (a+b,0) (a,b) n hit
  have right : Returns d (b*b,(a+b)*b) n := by
    simpa [seedAction,Nat.add_mul,Nat.mul_add,Nat.mul_comm] using return_seed_action d (0,b) (a,b) n hit
  have gap : Returns d (seedDet a b,0) n := by
    rw [Nat.mul_comm (a+b) a] at left
    rcases le_total (a*(a+b)) (b*b) with le | le
    · simpa [seedDet,Nat.sub_eq_zero_of_le le] using seed_gap le left right
    · simpa [seedDet,Nat.sub_eq_zero_of_le le] using seed_gap le right left
  apply (return_scaled_seed hd (seedDet a b) (0,1) n).mp
  simpa [next,scalePair] using (return_advance_iff d _ n).mpr gap

theorem seed_return_coprime_determinant {d a b : ℕ} (hd : 0<d)
    (cop : d.Coprime (seedDet a b)) (n : ℕ) : Returns d (a,b) n ↔ Returns d (0,1) n := by
  refine ⟨fun h => ?_,fun h => (fib_return_universal d n).mp h (a,b)⟩
  simpa [cop.gcd_eq_one] using seed_return_reduced hd h

theorem seed_period_coprime_determinant {d a b : ℕ} (hd : 0<d)
    (cop : d.Coprime (seedDet a b)) (p : ℕ) : ExactPeriod d (a,b) p ↔ ExactPeriod d (0,1) p := by
  simp only [ExactPeriod,seed_return_coprime_determinant hd cop]

theorem seed_period_determinant_bounds {d a b p q t : ℕ} (hd : 0<d)
    (small : ExactPeriod (d/d.gcd (seedDet a b)) (0,1) p)
    (seed : ExactPeriod d (a,b) q) (large : ExactPeriod d (0,1) t) : p ∣ q ∧ q ∣ t := by
  exact ⟨(small.2 q).mp (seed_return_reduced hd ((seed.2 q).mpr (dvd_refl _))),
    seed_period_divides_pisano large seed⟩

theorem seed_root_determinant (d s : ℕ) :
    d ∣ seedDet 1 s ↔ s*s ≡ 1+s [MOD d] := by
  simp only [seedDet,one_mul]
  rcases le_total (s*s) (1+s) with le | le
  · simp only [Nat.sub_eq_zero_of_le le,Nat.add_zero,Nat.modEq_iff_dvd' le]
  · rw [Nat.sub_eq_zero_of_le le,Nat.zero_add,Nat.ModEq.comm,Nat.modEq_iff_dvd' le]

theorem geometric_seed_orbit {d s : ℕ} (root : s*s ≡ 1+s [MOD d]) (n : ℕ) :
    orbit (step d) (residue d (1,s)) n = residue d (s^n,s^(n+1)) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit,ih]
    have h := root.symm.mul_left (s^n)
    have sum : s^n*(1+s)=s^n+s^(n+1) := by ring
    have prod : s^n*(s*s)=s^(n+1+1) := by ring
    rw [sum,prod] at h
    apply Prod.ext <;> simp only [step,residue,next,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod]
    exact h

theorem geometric_seed_return {d s : ℕ} (root : s*s ≡ 1+s [MOD d]) (n : ℕ) :
    Returns d (1,s) n ↔ s^n ≡ 1 [MOD d] := by
  unfold Returns
  rw [geometric_seed_orbit root]
  simp only [residue,Prod.mk.injEq]
  change (s^n ≡ 1 [MOD d] ∧ s^(n+1) ≡ s [MOD d]) ↔ _
  constructor
  · exact And.left
  · intro h
    exact ⟨h,by simpa only [pow_succ,one_mul] using h.mul_right s⟩

theorem geometric_seed_period {d s : ℕ} (root : s*s ≡ 1+s [MOD d]) (p : ℕ) :
    ExactPeriod d (1,s) p ↔ 0<p ∧ s^p ≡ 1 [MOD d] ∧
      ∀ k, 0<k → s^k ≡ 1 [MOD d] → p≤k := by
  constructor
  · rintro ⟨hp,ret⟩
    exact ⟨hp,(geometric_seed_return root p).mp ((ret p).mpr (dvd_refl p)),
      fun k hk h => Nat.le_of_dvd hk ((ret k).mp ((geometric_seed_return root k).mpr h))⟩
  · rintro ⟨hp,hit,least⟩
    exact ⟨hp,return_iff_multiple _ _ p hp ((geometric_seed_return root p).mpr hit)
      (fun k hk h => least k hk ((geometric_seed_return root k).mp h))⟩

theorem prime_seed_return_test {d : ℕ} (prime : d.Prime) (s n : ℕ) :
    Returns d (1,s) n ↔ if s*s ≡ 1+s [MOD d] then s^n ≡ 1 [MOD d] else Returns d (0,1) n := by
  split_ifs with h
  · exact geometric_seed_return h n
  · exact seed_return_coprime_determinant prime.pos
      (prime.coprime_iff_not_dvd.mpr (fun div => h ((seed_root_determinant d s).mp div))) n

theorem mod_eleven_seed_periods :
    ExactPeriod 11 (1,4) 5 ∧ ExactPeriod 11 (1,8) 10 ∧ ExactPeriod 11 (0,1) 10 := by
  exact ⟨(exact_period_certificate ..).2 (by decide),(exact_period_certificate ..).2 (by decide),
    (exact_period_certificate ..).2 (by decide)⟩

theorem seed_return_same_residues {d : ℕ} {x y : Pair} (eq : residue d x=residue d y) (n : ℕ) :
    Returns d x n ↔ Returns d y n := by simp only [Returns,eq]

theorem seed_slope_unique {d a : ℕ} (hd : 1<d) (unit : d.Coprime a) (b : ℕ) :
    ∃! s, s<d ∧ a*s ≡ b [MOD d] := by
  obtain ⟨s,hs,eq⟩ := Nat.exists_mul_mod_eq_of_coprime b unit.symm (by omega)
  refine ⟨s,⟨hs,eq⟩,?_⟩
  rintro t ⟨ht,h⟩
  have same : t ≡ s [MOD d] := Nat.ModEq.cancel_left_of_coprime unit (h.trans (Nat.ModEq.symm eq))
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hs] using same

theorem seed_slope_return {d a b s : ℕ} (hd : 0<d) (unit : d.Coprime a)
    (slope : a*s ≡ b [MOD d]) (n : ℕ) : Returns d (a,b) n ↔ Returns d (1,s) n := by
  have eq : residue d (a,b) = residue d (scalePair a (1,s)) := by
    apply Prod.ext <;> simp only [residue,scalePair,mul_one]
    exact slope.symm
  exact (seed_return_same_residues eq n).trans (by simpa [unit.gcd_eq_one] using return_scaled_seed hd a (1,s) n)

theorem seed_return_zero_first {d a : ℕ} (hd : 0<d) (zero : d ∣ a) (b n : ℕ) :
    Returns d (a,b) n ↔ Returns (d/d.gcd b) (0,1) n := by
  have eq : residue d (a,b)=residue d (scalePair b (0,1)) := by
    simp [residue,scalePair,Nat.mod_eq_zero_of_dvd zero]
  exact (seed_return_same_residues eq n).trans (return_scaled_seed hd b (0,1) n)

theorem prime_pair_return_test {d : ℕ} (prime : d.Prime) (a b n : ℕ) :
    Returns d (a,b) n ↔ if d ∣ a then Returns (d/d.gcd b) (0,1) n else
      ∃ s, s<d ∧ a*s ≡ b [MOD d] ∧ (if s*s ≡ 1+s [MOD d] then s^n ≡ 1 [MOD d] else Returns d (0,1) n) := by
  split_ifs with zero
  · exact seed_return_zero_first prime.pos zero b n
  · have unit := prime.coprime_iff_not_dvd.mpr zero
    obtain ⟨s,⟨lt,eq⟩,_⟩ := seed_slope_unique prime.one_lt unit b
    constructor
    · intro hit
      exact ⟨s,lt,eq,(prime_seed_return_test prime s n).mp ((seed_slope_return prime.pos unit eq n).mp hit)⟩
    · rintro ⟨t,_,ht,ret⟩
      exact (seed_slope_return prime.pos unit ht n).mpr ((prime_seed_return_test prime t n).mpr ret)

/-- The least positive exponent returning a scalar to one modulo d. -/
def ScalarOrder (d s q : ℕ) : Prop :=
  0<q ∧ s^q ≡ 1 [MOD d] ∧ ∀ k, 0<k → s^k ≡ 1 [MOD d] → q≤k

theorem seed_period_one_iff (d a b : ℕ) : ExactPeriod d (a,b) 1 ↔ d ∣ a ∧ d ∣ b := by
  have fixed : Returns d (a,b) 1 ↔ d ∣ a ∧ d ∣ b := by
    rw [returns_coords]
    change (b ≡ a [MOD d] ∧ a+b ≡ b [MOD d]) ↔ _
    rw [Nat.add_modEq_right_iff]
    constructor
    · rintro ⟨eq,da⟩
      exact ⟨da,Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr da))⟩
    · rintro ⟨da,db⟩
      exact ⟨(Nat.modEq_zero_iff_dvd.mpr db).trans (Nat.modEq_zero_iff_dvd.mpr da).symm,da⟩
  constructor
  · intro h
    exact fixed.mp ((h.2 1).mpr (dvd_refl 1))
  · intro div
    refine ⟨by decide,fun n => iff_of_true ?_ (one_dvd n)⟩
    unfold Returns
    simpa only [one_mul] using return_multiple (step d) (residue d (a,b)) 1 n (fixed.mpr div)

theorem prime_seed_period_alternatives {d a b q : ℕ} (prime : d.Prime)
    (nz : ¬(d ∣ a ∧ d ∣ b)) (period : ExactPeriod d (a,b) q) :
    ExactPeriod d (0,1) q ∨ ∃ s<d, s*s ≡ 1+s [MOD d] ∧ ScalarOrder d s q := by
  by_cases za : d ∣ a
  · have unit := prime.coprime_iff_not_dvd.mpr (fun db => nz ⟨za,db⟩)
    left
    simpa only [ExactPeriod,seed_return_zero_first prime.pos za,unit.gcd_eq_one,Nat.div_one] using period
  · have unit := prime.coprime_iff_not_dvd.mpr za
    obtain ⟨s,⟨lt,eq⟩,_⟩ := seed_slope_unique prime.one_lt unit b
    have norm : ExactPeriod d (1,s) q := by
      simpa only [ExactPeriod,seed_slope_return prime.pos unit eq] using period
    by_cases root : s*s ≡ 1+s [MOD d]
    · exact Or.inr ⟨s,lt,root,(geometric_seed_period root q).mp norm⟩
    · left
      simpa only [ExactPeriod,prime_seed_return_test prime,ite_eq_right root] using norm

theorem prime_nonzero_period_spectrum {d : ℕ} (prime : d.Prime) (q : ℕ) :
    (∃ a b, ¬(d ∣ a ∧ d ∣ b) ∧ ExactPeriod d (a,b) q) ↔
    ExactPeriod d (0,1) q ∨ ∃ s<d, s*s ≡ 1+s [MOD d] ∧ ScalarOrder d s q := by
  constructor
  · rintro ⟨a,b,nz,h⟩
    exact prime_seed_period_alternatives prime nz h
  · rintro (fib | ⟨s,_,root,order⟩)
    · exact ⟨0,1,fun div => prime.not_dvd_one div.2,fib⟩
    · exact ⟨1,s,fun div => prime.not_dvd_one div.1,(geometric_seed_period root q).mpr order⟩

theorem prime_period_spectrum {d : ℕ} (prime : d.Prime) (q : ℕ) :
    (∃ a b, ExactPeriod d (a,b) q) ↔ q=1 ∨ ExactPeriod d (0,1) q ∨
      ∃ s<d, s*s ≡ 1+s [MOD d] ∧ ScalarOrder d s q := by
  constructor
  · rintro ⟨a,b,h⟩
    by_cases zero : d ∣ a ∧ d ∣ b
    · exact Or.inl (exact_period_unique h ((seed_period_one_iff ..).mpr zero))
    · exact Or.inr (prime_seed_period_alternatives prime zero h)
  · rintro (rfl | other)
    · exact ⟨0,0,(seed_period_one_iff ..).mpr ⟨dvd_zero _,dvd_zero _⟩⟩
    · obtain ⟨a,b,_,h⟩ := (prime_nonzero_period_spectrum prime q).mpr other
      exact ⟨a,b,h⟩

theorem rootless_prime_period {d a b q : ℕ} (prime : d.Prime) (nz : ¬(d ∣ a ∧ d ∣ b))
    (none : ∀ s<d, ¬(s*s ≡ 1+s [MOD d])) (fib : ExactPeriod d (0,1) q) :
    ExactPeriod d (a,b) q := by
  obtain ⟨t,hp,_,hits⟩ := bounded_exact_period d prime.pos (a,b)
  have seed : ExactPeriod d (a,b) t := ⟨hp,hits⟩
  rcases prime_seed_period_alternatives prime nz seed with h | ⟨s,lt,root,_⟩
  · exact exact_period_unique h fib ▸ seed
  · exact (none s lt root).elim

theorem mod_eleven_period_spectrum (q : ℕ) :
    (∃ a b, ExactPeriod 11 (a,b) q) ↔ q=1 ∨ q=5 ∨ q=10 := by
  obtain ⟨four,eight,fib⟩ := mod_eleven_seed_periods
  constructor
  · intro h
    rcases (prime_period_spectrum (d:=11) (by decide) q).mp h with one | f | ⟨s,lt,root,ord⟩
    · exact Or.inl one
    · exact Or.inr (Or.inr (exact_period_unique f fib))
    · have roots : ∀ i : Fin 11, i.val*i.val ≡ 1+i.val [MOD 11] → i.val=4 ∨ i.val=8 := by decide
      have period := (geometric_seed_period root q).mpr ord
      rcases roots ⟨s,lt⟩ root with rfl | rfl
      · exact Or.inr (Or.inl (exact_period_unique period four))
      · exact Or.inr (Or.inr (exact_period_unique period eight))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,0,(seed_period_one_iff ..).mpr ⟨dvd_zero _,dvd_zero _⟩⟩
    · exact ⟨1,4,four⟩
    · exact ⟨0,1,fib⟩

/-- Absolute determinant of the two starting pairs. -/
def pairDet (x y : Pair) : ℕ := x.1*y.2-x.2*y.1 + (x.2*y.1-x.1*y.2)

theorem pair_determinant_advance (x y : Pair) : pairDet (next x) (next y) = pairDet x y := by
  unfold pairDet next
  simp only
  have balance : x.2*(y.1+y.2)+x.1*y.2=(x.1+x.2)*y.2+x.2*y.1 := by ring
  omega

theorem pair_determinant_orbit (x y : Pair) (n : ℕ) :
    pairDet (orbit next x n) (orbit next y n)=pairDet x y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,orbit,pair_determinant_advance,ih]

private theorem return_scale {d n : ℕ} (s : ℕ) {x : Pair} (h : Returns d x n) :
    Returns d (scalePair s x) n := by
  simpa [scalePair,seedAction] using return_seed_action d (s,0) x n h

private theorem vertical_gap {d n u v z : ℕ} (le : u≤v) (lo : Returns d (z,u) n)
    (hi : Returns d (z,v) n) : Returns d (0,v-u) n := by
  apply (return_seed_sum_cancel (0,v-u) (z,u) lo).mp
  simpa [seedSum,Nat.sub_add_cancel le] using hi

theorem pair_return_reduced {d n : ℕ} (hd : 0<d) {x y : Pair}
    (hx : Returns d x n) (hy : Returns d y n) : Returns (d/d.gcd (pairDet x y)) (0,1) n := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,e⟩ := y
  have l : Returns d (a*c,b*c) n := by simpa [scalePair,Nat.mul_comm] using return_scale c hx
  have r : Returns d (a*c,a*e) n := return_scale a hy
  apply (return_scaled_seed hd (pairDet (a,b) (c,e)) (0,1) n).mp
  simp only [scalePair,pairDet,mul_zero,mul_one]
  rcases le_total (b*c) (a*e) with le | le
  · simpa [Nat.sub_eq_zero_of_le le] using vertical_gap le l r
  · simpa [Nat.sub_eq_zero_of_le le] using vertical_gap le r l

theorem basis_return_test {d : ℕ} (hd : 0<d) (x y : Pair) (unit : d.Coprime (pairDet x y)) (n : ℕ) :
    Returns d (0,1) n ↔ Returns d x n ∧ Returns d y n := by
  refine ⟨fun h => ⟨(fib_return_universal ..).mp h x,(fib_return_universal ..).mp h y⟩,?_⟩
  rintro ⟨hx,hy⟩
  simpa [unit.gcd_eq_one] using pair_return_reduced hd hx hy

theorem basis_period_lcm {d p q : ℕ} (hd : 0<d) {x y : Pair} (unit : d.Coprime (pairDet x y))
    (px : ExactPeriod d x p) (qy : ExactPeriod d y q) : ExactPeriod d (0,1) (p.lcm q) := by
  refine ⟨Nat.lcm_pos px.1 qy.1,fun n => ?_⟩
  rw [basis_return_test hd x y unit,px.2,qy.2,Nat.lcm_dvd_iff]

theorem split_root_return {d s t : ℕ} (hd : 0<d) (le : s≤t) (unit : d.Coprime (t-s))
    (rs : s*s ≡ 1+s [MOD d]) (rt : t*t ≡ 1+t [MOD d]) (n : ℕ) :
    Returns d (0,1) n ↔ s^n ≡ 1 [MOD d] ∧ t^n ≡ 1 [MOD d] := by
  have det : d.Coprime (pairDet (1,s) (1,t)) := by simpa [pairDet,Nat.sub_eq_zero_of_le le] using unit
  rw [basis_return_test hd _ _ det,geometric_seed_return rs,geometric_seed_return rt]

theorem split_root_period_lcm {d s t p q : ℕ} (hd : 0<d) (le : s≤t) (unit : d.Coprime (t-s))
    (rs : s*s ≡ 1+s [MOD d]) (rt : t*t ≡ 1+t [MOD d]) (os : ScalarOrder d s p) (ot : ScalarOrder d t q) :
    ExactPeriod d (0,1) (p.lcm q) := by
  apply basis_period_lcm hd _ ((geometric_seed_period rs _).mpr os) ((geometric_seed_period rt _).mpr ot)
  simpa [pairDet,Nat.sub_eq_zero_of_le le] using unit

theorem prime_split_period_lcm {d s t p q : ℕ} (prime : d.Prime) (lt : s<t) (upper : t<d)
    (rs : s*s ≡ 1+s [MOD d]) (rt : t*t ≡ 1+t [MOD d]) (os : ScalarOrder d s p) (ot : ScalarOrder d t q) :
    ExactPeriod d (0,1) (p.lcm q) := by
  apply split_root_period_lcm prime.pos lt.le _ rs rt os ot
  exact prime.coprime_iff_not_dvd.mpr (fun div => by have := Nat.le_of_dvd (by omega : 0<t-s) div; omega)

theorem nonunit_root_gap_example :
    43*43 ≡ 1+43 [MOD 95] ∧ 53*53 ≡ 1+53 [MOD 95] ∧ Nat.gcd 95 (53-43)=5 ∧
    Returns 95 (1,43) 36 ∧ Returns 95 (1,53) 36 ∧ ¬Returns 95 (0,1) 36 := by decide

theorem split_root_sum {d s t : ℕ} (le : s≤t) (unit : d.Coprime (t-s))
    (rs : s*s ≡ 1+s [MOD d]) (rt : t*t ≡ 1+t [MOD d]) : s+t ≡ 1 [MOD d] := by
  have gap : s+(t-s)=t := by omega
  have diff : (t-s)*(s+t)+s*s=t*t := by
    calc (t-s)*(s+t)+s*s = (t-s)*(s+(s+(t-s)))+s*s := by rw [gap]
         _ = (s+(t-s))*(s+(t-s)) := by ring
         _ = t*t := by rw [gap]
  have eq : (t-s)*(s+t)+s*s ≡ (t-s)*1+(1+s) [MOD d] := by
    rw [diff,show (t-s)*1+(1+s)=1+t by omega]
    exact rt
  exact Nat.ModEq.cancel_left_of_coprime unit (rs.add_right_cancel eq)

theorem conjugate_root_product {d s t : ℕ} (rs : s*s ≡ 1+s [MOD d]) (sum : s+t ≡ 1 [MOD d]) :
    s*t+1 ≡ 0 [MOD d] := by
  have m := sum.mul_left s
  have eq : (s*t+1)+s ≡ 0+s [MOD d] := calc
    (s*t+1)+s = s*t+(1+s) := by omega
    _ ≡ s*t+s*s [MOD d] := rs.symm.add_left _
    _ = s*(s+t) := by ring
    _ ≡ 0+s [MOD d] := by simpa using m
  exact Nat.ModEq.rfl.add_right_cancel eq

theorem negative_unit_powers {d u : ℕ} (neg : u+1 ≡ 0 [MOD d]) (k : ℕ) :
    u^(2*k) ≡ 1 [MOD d] ∧ u^(2*k+1) ≡ u [MOD d] := by
  have sq : u^2 ≡ 1 [MOD d] := by
    apply Nat.ModEq.add_right_cancel' u
    calc
      u^2+u = u*(u+1) := by ring
      _ ≡ 0 [MOD d] := by simpa using neg.mul_left u
      _ ≡ 1+u [MOD d] := by simpa only [add_comm 1 u] using neg.symm
  have even : u^(2*k) ≡ 1 [MOD d] := by simpa only [pow_mul,one_pow] using sq.pow k
  exact ⟨even,by simpa only [pow_succ,one_mul] using even.mul_right u⟩

theorem negative_unit_power_test {d u : ℕ} (hd : 2<d) (neg : u+1 ≡ 0 [MOD d]) (n : ℕ) :
    u^n ≡ 1 [MOD d] ↔ 2 ∣ n := by
  constructor
  · intro ret
    by_contra odd
    have idx : n=2*(n/2)+1 := by omega
    rw [idx] at ret
    have one := (negative_unit_powers neg (n/2)).2.symm.trans ret
    have bad : 2 ≡ 0 [MOD d] := (one.add_right 1).symm.trans neg
    exact (Nat.not_le.mpr hd) (Nat.le_of_dvd (by decide) (Nat.modEq_zero_iff_dvd.mp bad))
  · rintro ⟨k,rfl⟩
    exact (negative_unit_powers neg k).1

theorem split_one_root_return {d s t : ℕ} (hd : 2<d) (unit : d.Coprime (pairDet (1,s) (1,t)))
    (rs : s*s ≡ 1+s [MOD d]) (rt : t*t ≡ 1+t [MOD d]) (n : ℕ) :
    Returns d (0,1) n ↔ 2 ∣ n ∧ s^n ≡ 1 [MOD d] := by
  rw [basis_return_test (by omega) _ _ unit,geometric_seed_return rs,geometric_seed_return rt]
  have sum : s+t ≡ 1 [MOD d] := by
    rcases le_total s t with le | le
    · exact split_root_sum le (by simpa [pairDet,Nat.sub_eq_zero_of_le le] using unit) rs rt
    · rw [Nat.add_comm]
      exact split_root_sum le (by simpa [pairDet,Nat.sub_eq_zero_of_le le] using unit) rt rs
  have par := negative_unit_power_test hd (conjugate_root_product rs sum) n
  rw [mul_pow] at par
  have collapse (hs : s^n ≡ 1 [MOD d]) : s^n*t^n ≡ t^n [MOD d] := by simpa using hs.mul_right (t^n)
  exact ⟨fun ⟨hs,ht⟩ => ⟨par.mp ((collapse hs).trans ht),hs⟩,
    fun ⟨he,hs⟩ => ⟨hs,(collapse hs).symm.trans (par.mpr he)⟩⟩

theorem split_one_root_period {d s t q : ℕ} (hd : 2<d) (unit : d.Coprime (pairDet (1,s) (1,t)))
    (rs : s*s ≡ 1+s [MOD d]) (rt : t*t ≡ 1+t [MOD d]) (order : ScalarOrder d s q) :
    ExactPeriod d (0,1) (Nat.lcm 2 q) := by
  have per := (geometric_seed_period rs q).mpr order
  refine ⟨Nat.lcm_pos (by decide) per.1,fun n => ?_⟩
  rw [split_one_root_return hd unit rs rt,← geometric_seed_return rs,per.2,Nat.lcm_dvd_iff]

def companionRoot (d s : ℕ) := (1+(d-1)*s)%d

theorem companion_root_sum {d : ℕ} (hd : 0<d) (s : ℕ) :
    s+companionRoot d s ≡ 1 [MOD d] := by
  have pos : 1+(d-1)=d := by omega
  calc s+companionRoot d s ≡ s+(1+(d-1)*s) [MOD d] := (Nat.mod_modEq ..).add_left s
       _ = 1+(1+(d-1))*s := by ring
       _ ≡ 1 [MOD d] := by rw [pos]; simp [Nat.ModEq]

theorem companion_root_equation {d s : ℕ} (hd : 0<d) (rs : s*s ≡ 1+s [MOD d]) :
    companionRoot d s * companionRoot d s ≡ 1+companionRoot d s [MOD d] := by
  let t := companionRoot d s
  have sum : s+t ≡ 1 [MOD d] := companion_root_sum hd s
  have neg := conjugate_root_product rs sum
  have m := sum.mul_right t
  calc t*t ≡ t*t+(s*t+1) [MOD d] := by simpa using neg.symm.add_left (t*t)
       _ = (s+t)*t+1 := by ring
       _ ≡ 1+t [MOD d] := by simpa [Nat.add_comm] using m.add_right 1

private theorem gap_square (s t : ℕ) :
    pairDet (1,s) (1,t)^2+4*s*t=(s+t)^2 := by
  have aux (x y : ℕ) (le : x≤y) : (y-x)^2+4*x*y=(x+y)^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    simp only [Nat.add_sub_cancel_left]; ring
  rcases le_total s t with le | le
  · simpa [pairDet,Nat.sub_eq_zero_of_le le] using aux s t le
  · simpa [pairDet,Nat.sub_eq_zero_of_le le,Nat.add_comm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using aux t s le

theorem root_gap_discriminant {d s t : ℕ} (rs : s*s ≡ 1+s [MOD d]) (sum : s+t ≡ 1 [MOD d]) :
    pairDet (1,s) (1,t)^2 ≡ 5 [MOD d] := by
  let g := pairDet (1,s) (1,t)
  have neg := (conjugate_root_product rs sum).mul_left 4
  calc g^2 ≡ g^2+4*(s*t+1) [MOD d] := by simpa using neg.symm.add_left (g^2)
       _ = (g^2+4*s*t)+4 := by ring
       _ = (s+t)^2+4 := by rw [show g^2+4*s*t=(s+t)^2 from gap_square s t]
       _ ≡ 5 [MOD d] := by simpa using (sum.pow 2).add_right 4

theorem root_gap_unit_iff {d s t : ℕ} (rs : s*s ≡ 1+s [MOD d]) (sum : s+t ≡ 1 [MOD d]) :
    d.Coprime (pairDet (1,s) (1,t)) ↔ d.Coprime 5 := by
  rw [← Nat.coprime_pow_right_iff (by decide : 0<2)]
  have eq := (root_gap_discriminant rs sum).gcd_eq
  simpa only [Nat.Coprime,Nat.gcd_comm d] using (congrArg (fun k => k=1) eq).to_iff

theorem single_root_return {d s : ℕ} (hd : 2<d) (five : d.Coprime 5) (rs : s*s ≡ 1+s [MOD d]) (n : ℕ) :
    Returns d (0,1) n ↔ 2 ∣ n ∧ s^n ≡ 1 [MOD d] := by
  have pos : 0<d := by omega
  exact split_one_root_return hd ((root_gap_unit_iff rs (companion_root_sum pos s)).mpr five)
    rs (companion_root_equation pos rs) n

theorem single_root_period {d s q : ℕ} (hd : 2<d) (five : d.Coprime 5)
    (rs : s*s ≡ 1+s [MOD d]) (order : ScalarOrder d s q) : ExactPeriod d (0,1) (Nat.lcm 2 q) := by
  have pos : 0<d := by omega
  exact split_one_root_period hd ((root_gap_unit_iff rs (companion_root_sum pos s)).mpr five)
    rs (companion_root_equation pos rs) order

theorem ramified_five_example :
    3*3 ≡ 1+3 [MOD 5] ∧ ScalarOrder 5 3 4 ∧ ExactPeriod 5 (0,1) 20 := by
  exact ⟨by decide,(geometric_seed_period (by decide : 3*3 ≡ 1+3 [MOD 5]) 4).mp
    ((exact_period_certificate ..).2 (by decide)),pisano_five⟩

/-- The first p reduced states starting from x, in recurrence order. -/
def cycleStates (d : ℕ) (x : Pair) (p : ℕ) : List Pair :=
  (List.range p).map (orbit (step d) (residue d x))

theorem exact_period_same_residues {d : ℕ} {x y : Pair} (eq : residue d x=residue d y) (p : ℕ) :
    ExactPeriod d x p ↔ ExactPeriod d y p := by
  simp only [ExactPeriod, seed_return_same_residues eq]

theorem exact_period_orbit (d : ℕ) (x : Pair) (k p : ℕ) :
    ExactPeriod d (orbit next x k) p ↔ ExactPeriod d x p := by
  induction k with
  | zero => rfl
  | succ k ih => exact (exact_period_advance d _ p).trans ih

theorem exact_period_cycle_member {d p m : ℕ} {x y : Pair}
    (mem : residue d y ∈ cycleStates d x m) : ExactPeriod d y p ↔ ExactPeriod d x p := by
  obtain ⟨k,_,eq⟩ := List.mem_map.mp mem
  exact (exact_period_same_residues (eq.symm.trans (residue_orbit d k x).symm) p).trans
    (exact_period_orbit d x k p)

theorem cycle_phase_collision {d p : ℕ} {x : Pair} (period : ExactPeriod d x p) (j n : ℕ) :
    orbit (step d) (residue d x) (j+n) = orbit (step d) (residue d x) j ↔ p ∣ n := by
  have rotated := (exact_period_orbit d x j p).mpr period
  simpa only [Returns, ← residue_orbit, ← orbit_add] using rotated.2 n

theorem cycle_phase_distinct {d p i j : ℕ} {x : Pair} (period : ExactPeriod d x p)
    (lt : i<j) (bound : j<p) :
    orbit (step d) (residue d x) i ≠ orbit (step d) (residue d x) j := by
  intro eq
  have hit := (cycle_phase_collision period i (j-i)).mp (by simpa only [show i+(j-i)=j by omega] using eq.symm)
  have := Nat.le_of_dvd (by omega : 0<j-i) hit
  omega

theorem cycle_phase_unique {d p : ℕ} {x y : Pair} (period : ExactPeriod d x p)
    (mem : y ∈ cycleStates d x p) :
    ∃! k, k<p ∧ orbit (step d) (residue d x) k=y := by
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hk
  refine ⟨k,⟨lt,eq⟩,?_⟩
  rintro j ⟨bound,same⟩
  rcases lt_trichotomy j k with earlier | sameIndex | later
  · exact False.elim (cycle_phase_distinct period earlier lt (same.trans eq.symm))
  · exact sameIndex
  · exact False.elim (cycle_phase_distinct period later bound (eq.trans same.symm))

/-- Classify a reduced residue pair modulo five. -/
def fiveClass (a b : ℕ) : ℕ :=
  if (a,b)=(0,0) then 1 else if b=(3*a)%5 then 4 else 20

def fiveRepresentative (p : ℕ) : Pair :=
  if p=1 then (0,0) else if p=4 then (1,3) else (0,1)

theorem mod_five_cycle_cover (a b : ℕ) :
    let p := fiveClass (a%5) (b%5)
    residue 5 (a,b) ∈ cycleStates 5 (fiveRepresentative p) p := by
  have cover : ∀ i j : Fin 5, (i.val,j.val) ∈ cycleStates 5
      (fiveRepresentative (fiveClass i.val j.val)) (fiveClass i.val j.val) := by decide
  exact cover ⟨a%5,Nat.mod_lt _ (by decide)⟩ ⟨b%5,Nat.mod_lt _ (by decide)⟩

theorem mod_five_seed_period (a b : ℕ) : ExactPeriod 5 (a,b) (fiveClass (a%5) (b%5)) := by
  apply (exact_period_cycle_member (mod_five_cycle_cover a b)).mpr
  unfold fiveClass
  split
  · exact (exact_period_certificate ..).2 (by decide)
  · split
    · exact (exact_period_certificate ..).2 (by decide)
    · exact pisano_five

theorem mod_five_unique_phase (a b : ℕ) :
    let p := fiveClass (a%5) (b%5)
    ∃! k, k<p ∧ orbit (step 5) (fiveRepresentative p) k=residue 5 (a,b) := by
  have mem := mod_five_cycle_cover a b
  have per := (exact_period_cycle_member mem).mp (mod_five_seed_period a b)
  have reduced (q : ℕ) : residue 5 (fiveRepresentative q)=fiveRepresentative q := by
    unfold fiveRepresentative; split <;> first | decide | (split <;> decide)
  simpa only [reduced] using cycle_phase_unique per mem

theorem mod_five_seed_return (a b n : ℕ) :
    Returns 5 (a,b) n ↔ fiveClass (a%5) (b%5) ∣ n :=
  (mod_five_seed_period a b).2 n

theorem mod_five_period_spectrum (q : ℕ) :
    (∃ a b, ExactPeriod 5 (a,b) q) ↔ q=1 ∨ q=4 ∨ q=20 := by
  constructor
  · rintro ⟨a,b,h⟩
    rw [exact_period_unique h (mod_five_seed_period a b)]
    unfold fiveClass
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,0,mod_five_seed_period 0 0⟩
    · exact ⟨1,3,mod_five_seed_period 1 3⟩
    · exact ⟨0,1,pisano_five⟩

def fiveClassCount (p : ℕ) : ℕ :=
  ((List.range 5).flatMap (fun a => (List.range 5).map (fiveClass a))).count p

theorem mod_five_cycle_counts : fiveClassCount 1=1 ∧ fiveClassCount 4=4 ∧ fiveClassCount 20=20 := by decide


theorem block_return_test {d t p a b : ℕ} (hd : 0<d)
    (block : orbit next (1,0) p=(1+d*a,d*b)) :
    Returns (d*t) (0,1) p ↔ t ∣ a ∧ t ∣ b := by
  have rot : Returns (d*t) (0,1) p ↔ Returns (d*t) (1,0) p := return_advance_iff (d*t) (1,0) p
  rw [rot,returns_coords,block]
  change (1+d*a ≡ 1 [MOD d*t] ∧ d*b ≡ 0 [MOD d*t]) ↔ _
  have first : 1+d*a ≡ 1 [MOD d*t] ↔ d*t ∣ d*a := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by omega : 1≤1+d*a)]
    simp
  rw [first,Nat.modEq_zero_iff_dvd]
  simp [Nat.mul_dvd_mul_iff_left hd]

theorem lift_return_equivalence {d t n : ℕ} (hd : 1<d) (ht : 0<t)
    (square : t*t ∣ d) (hit : Returns d (0,1) n) :
    Returns (d*t*t) (0,1) (n*t) ↔ Returns (d*t) (0,1) n := by
  obtain ⟨a,b,block⟩ := block_coefficients d n hd hit
  obtain ⟨r,s,eq⟩ := block_expansion d n a b block t
  obtain ⟨h,dh⟩ := square
  have nextBlock : orbit next (1,0) (n*t) =
      (1+(d*t)*(a+t*(h*r)),(d*t)*(b+t*(h*s))) := by
    rw [eq,dh]; congr 1 <;> ring
  rw [block_return_test (Nat.mul_pos (by omega) ht) nextBlock,block_return_test (by omega) block]
  simp only [Nat.dvd_iff_mod_eq_zero,Nat.add_mul_mod_self_left]

theorem full_lift_step {d t p : ℕ} (hd : 1<d) (ht : 0<t) (square : t*t ∣ d)
    (old : ExactPeriod d (0,1) p) (lifted : ExactPeriod (d*t) (0,1) (p*t)) :
    ExactPeriod (d*t*t) (0,1) (p*t*t) := by
  have hit := return_lift (d*t) t (p*t) (by nlinarith) (dvd_mul_left t d)
    ((lifted.2 _).mpr (dvd_refl _))
  refine ⟨Nat.mul_pos lifted.1 ht,fun n => ⟨?_,?_⟩⟩
  · intro hn
    obtain ⟨k,hk⟩ := (lifted.2 n).mp (return_project (dvd_mul_right (d*t) t) _ n hn)
    have idx : n=p*k*t := by rw [hk]; ring
    have base := (old.2 (p*k)).mpr (dvd_mul_right p k)
    have mid := (lift_return_equivalence hd ht square base).mp (idx ▸ hn)
    rw [idx]
    exact Nat.mul_dvd_mul_right ((lifted.2 _).mp mid) t
  · rintro ⟨k,rfl⟩
    exact return_multiple _ _ _ k hit

theorem full_lift_tower {d t p : ℕ} (hd : 1<d) (ht : 0<t) (square : t*t ∣ d)
    (old : ExactPeriod d (0,1) p) (lifted : ExactPeriod (d*t) (0,1) (p*t)) (j : ℕ) :
    ExactPeriod (d*t^j) (0,1) (p*t^j) := by
  have chain (k : ℕ) : ExactPeriod (d*t^k) (0,1) (p*t^k) ∧
      ExactPeriod (d*t^k*t) (0,1) (p*t^k*t) := by
    induction k with
    | zero => simpa using And.intro old lifted
    | succ k ih =>
      have lower : 1<d*t^k := lt_of_lt_of_le hd (Nat.le_mul_of_pos_right d (pow_pos ht k))
      have high := full_lift_step lower ht (dvd_mul_of_dvd_left square (t^k)) ih.1 ih.2
      simpa only [pow_succ,← Nat.mul_assoc] using And.intro ih.2 high
  exact (chain j).1

theorem pisano_nine : ExactPeriod 9 (0,1) 24 := (exact_period_certificate ..).2 (by decide)
theorem pisano_twenty_seven : ExactPeriod 27 (0,1) 72 := (exact_period_certificate ..).2 (by decide)

theorem pisano_two_powers (j : ℕ) : ExactPeriod (2^(j+1)) (0,1) (3*2^j) := by
  cases j with
  | zero => exact pisano_two
  | succ j =>
    have h := full_lift_tower (d:=4) (t:=2) (p:=6) (by decide) (by decide) (by decide) pisano_four pisano_eight j
    convert h using 1 <;> ring

theorem pisano_three_powers (j : ℕ) : ExactPeriod (3^(j+1)) (0,1) (8*3^j) := by
  cases j with
  | zero => exact pisano_three
  | succ j =>
    have h := full_lift_tower (d:=9) (t:=3) (p:=24) (by decide) (by decide) (by decide) pisano_nine pisano_twenty_seven j
    convert h using 1 <;> ring

theorem pisano_five_powers (j : ℕ) : ExactPeriod (5^(j+1)) (0,1) (20*5^j) := by
  cases j with
  | zero => exact pisano_five
  | succ j =>
    have h := full_lift_tower (d:=25) (t:=5) (p:=100) (by decide) (by decide) (by decide) pisano_twenty_five pisano_one_twenty_five j
    convert h using 1 <;> ring

theorem pisano_ten_thousand : ExactPeriod 10000 (0,1) 15000 :=
  exact_period_lcm (pisano_two_powers 3) (pisano_five_powers 3)

theorem decimal_power_exact (j : ℕ) : ExactPeriod (10^(j+3)) (0,1) (1500*10^j) := by
  have h := full_lift_tower (d:=1000) (t:=10) (p:=1500) (by decide) (by decide) (by decide)
    pisano_thousand pisano_ten_thousand j
  convert h using 1; ring

theorem fib_sequence_shift_iff (d s : ℕ) :
    (∀ n, Nat.fib (s+n) ≡ Nat.fib n [MOD d]) ↔ Returns d (0,1) s := by
  constructor
  · intro shift
    rw [returns_coords,fib_pair]
    exact ⟨by simpa using shift 0,by simpa using shift 1⟩
  · intro ret n
    have eq := return_shift (step d) (residue d (0,1)) s n ret
    rw [← residue_orbit,← residue_orbit,fib_pair,fib_pair] at eq
    exact congrArg Prod.fst eq

def decimalPeriod : ℕ → ℕ
  | 0 => 1
  | 1 => 60
  | 2 => 300
  | j+3 => 1500*10^j

theorem decimal_width_exact (w : ℕ) : ExactPeriod (10^w) (0,1) (decimalPeriod w) := by
  match w with
  | 0 => exact (exact_period_certificate ..).2 (by decide)
  | 1 => exact pisano_ten
  | 2 => exact pisano_hundred
  | j+3 => exact decimal_power_exact j

theorem decimal_digit_shift (w s : ℕ) :
    (∀ n, Nat.fib (s+n) ≡ Nat.fib n [MOD 10^w]) ↔ decimalPeriod w ∣ s :=
  (fib_sequence_shift_iff _ _).trans ((decimal_width_exact w).2 s)


theorem seed_block_return_test {d t n a b : ℕ} (hd : 0<d)
    (block : orbit next (1,0) n=(1+d*a,d*b)) (u v : ℕ) :
    Returns (d*t) (u,v) n ↔ t ∣ u*a+v*b ∧ t ∣ v*a+(u+v)*b := by
  have id : seedAction (u,v) (1,0)=(u,v) := by simp [seedAction]
  have state : orbit next (u,v) n =
      (u+d*(u*a+v*b),v+d*(v*a+(u+v)*b)) := by
    calc orbit next (u,v) n = orbit next (seedAction (u,v) (1,0)) n := congrArg (fun x => orbit next x n) id.symm
         _ = _ := by rw [seed_superposition,block]; simp only [seedAction]; congr 1 <;> ring
  have cancel (c z : ℕ) : c+d*z ≡ c [MOD d*t] ↔ t ∣ z := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by omega : c≤c+d*z)]
    simp [Nat.mul_dvd_mul_iff_left hd]
  rw [returns_coords,state]
  exact and_congr (cancel ..) (cancel ..)

theorem seed_lift_return_equivalence {d t m n : ℕ} (hd : 1<d) (ht : 0<t)
    (factor : t*m ∣ d) (base : Returns d (0,1) n) (u v : ℕ) :
    Returns (d*t*m) (u,v) (n*t) ↔ Returns (d*m) (u,v) n := by
  obtain ⟨a,b,block⟩ := block_coefficients d n hd base
  obtain ⟨r,s,eq⟩ := block_expansion d n a b block t
  obtain ⟨h,dh⟩ := factor
  have lifted : orbit next (1,0) (n*t)=(1+(d*t)*(a+m*(h*r)),(d*t)*(b+m*(h*s))) := by
    rw [eq,dh]; congr 1 <;> ring
  have linear (i j : ℕ) : m ∣ i*(a+m*(h*r))+j*(b+m*(h*s)) ↔ m ∣ i*a+j*b := by
    rw [show i*(a+m*(h*r))+j*(b+m*(h*s))=i*a+j*b+m*(i*h*r+j*h*s) by ring]
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.add_mul_mod_self_left]
  rw [seed_block_return_test (Nat.mul_pos (by omega) ht) lifted,seed_block_return_test (by omega) block,
    linear,linear]

theorem seed_return_tower {d t m n : ℕ} (hd : 1<d) (ht : 0<t) (factor : t*m ∣ d)
    (base : Returns d (0,1) n) (u v : ℕ) (j : ℕ) :
    Returns (d*t^j*m) (u,v) (n*t^j) ↔ Returns (d*m) (u,v) n := by
  have divides : t ∣ d := dvd_trans (dvd_mul_right t m) factor
  induction j with
  | zero => simp
  | succ j ih =>
    have lower : 1<d*t^j := lt_of_lt_of_le hd (Nat.le_mul_of_pos_right d (pow_pos ht j))
    have eq := seed_lift_return_equivalence lower ht (dvd_mul_of_dvd_left factor (t^j))
      (return_lift_power d t n hd ht divides base j) u v
    simpa only [pow_succ,← Nat.mul_assoc] using eq.trans ih

theorem lucas_fivefold_period {d p : ℕ} (hd : 0<d) (old : ExactPeriod d (0,1) p)
    (hit : Returns (d*5) (2,1) p) : ExactPeriod (d*5) (2,1) p := by
  refine ⟨old.1,fun n => ⟨?_,?_⟩⟩
  · intro hn
    have low := lucas_return_reduced (by omega : 0<d*5) hn
    have g : (d*5).gcd 5=5 := Nat.gcd_eq_right (dvd_mul_left 5 d)
    exact (old.2 n).mp (by simpa [g] using low)
  · rintro ⟨k,rfl⟩
    exact return_multiple _ _ p k hit

set_option maxRecDepth 4096 in
private theorem lucas_return_125 : Returns 125 (2,1) 100 := by decide

theorem lucas_five_powers (j : ℕ) : ExactPeriod (5^(j+1)) (2,1) (4*5^j) := by
  cases j with
  | zero => exact lucas_period_five
  | succ j =>
    cases j with
    | zero => exact lucas_fivefold_period (d:=5) (by decide) pisano_five (by decide)
    | succ j =>
      have base := (pisano_twenty_five.2 100).mpr (dvd_refl _)
      have initial : Returns (25*5) (2,1) 100 := lucas_return_125
      have hit := (seed_return_tower (d:=25) (t:=5) (m:=5) (by decide) (by decide) (by decide) base 2 1 j).mpr initial
      have old := full_lift_tower (d:=25) (t:=5) (p:=100) (by decide) (by decide) (by decide)
        pisano_twenty_five pisano_one_twenty_five j
      have result := lucas_fivefold_period (by positivity) old hit
      convert result using 1 <;> ring


theorem lucas_decimal_power_exact (j : ℕ) : ExactPeriod (10^(j+3)) (2,1) (300*10^j) := by
  have small : ExactPeriod 200 (0,1) 300 := exact_period_lcm pisano_eight pisano_twenty_five
  have large : ExactPeriod (200*10) (0,1) (300*10) :=
    exact_period_lcm (pisano_two_powers 3) pisano_one_twenty_five
  have old := full_lift_tower (d:=200) (t:=10) (p:=300) (by decide) (by decide) (by decide) small large j
  have eight : Returns 8 (2,1) 300 := (fib_return_universal 8 300).mp ((pisano_eight.2 _).mpr (by decide)) _
  have five := ((lucas_five_powers 2).2 300).mpr (by decide)
  have initial : Returns (200*5) (2,1) 300 := (return_lcm 8 125 _ _).mpr ⟨eight,five⟩
  have base := (small.2 300).mpr (dvd_refl _)
  have hit := (seed_return_tower (d:=200) (t:=10) (m:=5) (by decide) (by decide) (by decide)
    base 2 1 j).mpr initial
  have result := lucas_fivefold_period (by positivity) old hit
  convert result using 1; ring

def seedTerm (x : Pair) (n : ℕ) : ℕ := (orbit next x n).1

theorem seed_sequence_shift_iff (d s : ℕ) (x : Pair) :
    (∀ n, seedTerm x (s+n) ≡ seedTerm x n [MOD d]) ↔ Returns d x s := by
  constructor
  · intro shift
    rw [returns_coords]
    exact ⟨by simpa [seedTerm,orbit] using shift 0,by simpa [seedTerm,orbit,next] using shift 1⟩
  · intro ret n
    have eq := return_shift (step d) (residue d x) s n ret
    rw [← residue_orbit,← residue_orbit] at eq
    exact congrArg Prod.fst eq

theorem lucas_decimal_width_exact (j : ℕ) :
    ExactPeriod (10^(j+1)) (2,1) (decimalPeriod (j+1)/5) := by
  match j with
  | 0 => exact lucas_decimal_period
  | 1 =>
    have four := (lucas_period_coprime_five (d:=4) (by decide) (by decide) 6).mpr pisano_four
    exact exact_period_lcm four (lucas_five_powers 1)
  | k+2 =>
    change ExactPeriod (10^(k+3)) (2,1) (1500*10^k/5)
    rw [show 1500*10^k=(300*10^k)*5 by ring,Nat.mul_div_cancel _ (by decide)]
    exact lucas_decimal_power_exact k

theorem lucas_decimal_shift (j s : ℕ) :
    (∀ n, seedTerm (2,1) (s+n) ≡ seedTerm (2,1) n [MOD 10^(j+1)]) ↔
      decimalPeriod (j+1)/5 ∣ s :=
  (seed_sequence_shift_iff ..).trans ((lucas_decimal_width_exact j).2 s)


/-- The common divisors of these coordinates are exactly the moduli returning at n. -/
def returnGcd (n : ℕ) := (Nat.fib n).gcd (Nat.fib (n+1)-1)

theorem return_gcd_test (d n : ℕ) : Returns d (0,1) n ↔ d ∣ returnGcd n := by
  unfold Returns
  rw [← residue_orbit,fib_pair]
  have pos : 0<Nat.fib (n+1) := Nat.fib_pos.mpr (by omega)
  change (Nat.fib n%d,Nat.fib (n+1)%d)=(0%d,1%d) ↔ _
  rw [Prod.mk.injEq]
  change (Nat.fib n ≡ 0 [MOD d] ∧ Nat.fib (n+1) ≡ 1 [MOD d]) ↔ _
  rw [Nat.modEq_zero_iff_dvd,Nat.ModEq.comm,Nat.modEq_iff_dvd' pos]
  exact Nat.dvd_gcd_iff.symm

theorem return_gcd_positive {n : ℕ} (hn : 0<n) : 0<returnGcd n :=
  Nat.gcd_pos_of_pos_left _ (Nat.fib_pos.mpr hn)

def divisionDepth (t : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | fuel+1,q => if t ∣ q then divisionDepth t fuel (q/t)+1 else 0

theorem power_depth_test {t q : ℕ} (ht : 1<t) (hq : 0<q) (k : ℕ) :
    t^k ∣ q ↔ k≤divisionDepth t q q := by
  suffices aux : ∀ fuel x, 0<x → x≤fuel → ∀ j, t^j ∣ x ↔ j≤divisionDepth t fuel x by
    exact aux q q hq le_rfl k
  intro fuel
  induction fuel with
  | zero => intro x hx bound; omega
  | succ fuel ih =>
    intro x hx bound j
    rw [divisionDepth]
    split
    · rename_i div
      have eq := Nat.mul_div_cancel' div
      have pos : 0<x/t := Nat.div_pos (Nat.le_of_dvd hx div) (by omega)
      have lt := Nat.div_lt_self hx ht
      cases j with
      | zero => simp
      | succ j =>
        calc t^(j+1) ∣ x ↔ t*t^j ∣ t*(x/t) := by rw [eq,pow_succ']
             _ ↔ t^j ∣ x/t := Nat.mul_dvd_mul_iff_left (by omega)
             _ ↔ _ := (ih (x/t) pos (by omega) j).trans (by omega)
    · rename_i miss
      cases j with
      | zero => simp
      | succ j =>
        have no : ¬ t^(j+1) ∣ x := fun h => miss (dvd_trans (by rw [pow_succ']; exact dvd_mul_right ..) h)
        simp [no]

def retentionCutoff (d t p : ℕ) : ℕ :=
  let q := returnGcd p/d
  divisionDepth t q q

theorem tower_retention_test {d t p : ℕ} (hd : 0<d) (ht : 1<t) (old : ExactPeriod d (0,1) p) (j : ℕ) :
    Returns (d*t^j) (0,1) p ↔ j≤retentionCutoff d t p := by
  have div := (return_gcd_test d p).mp ((old.2 p).mpr (dvd_refl _))
  have eq := Nat.mul_div_cancel' div
  have pos := Nat.div_pos (Nat.le_of_dvd (return_gcd_positive old.1) div) hd
  rw [return_gcd_test]
  calc d*t^j ∣ returnGcd p ↔ d*t^j ∣ d*(returnGcd p/d) := by rw [eq]
       _ ↔ t^j ∣ returnGcd p/d := Nat.mul_dvd_mul_iff_left hd
       _ ↔ _ := power_depth_test ht pos j

theorem tower_period_from_cutoff {d t p e : ℕ} (hd : 1<d) (prime : t.Prime) (square : t*t ∣ d)
    (old : ExactPeriod d (0,1) p) (last : Returns (d*t^e) (0,1) p) (miss : ¬Returns (d*t^e*t) (0,1) p)
    (j : ℕ) : ExactPeriod (d*t^j) (0,1) (p*t^(j-e)) := by
  have kept := (period_retained_iff (0,1) (dvd_mul_right d (t^e)) old).mpr last
  rcases le_total j e with le | le
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
    have factor : d*t^j ∣ d*t^e := ⟨t^k,by rw [hk,pow_add,Nat.mul_assoc]⟩
    simpa [Nat.sub_eq_zero_of_le le] using
      (period_retained_iff (0,1) (dvd_mul_right d (t^j)) old).mpr (return_project factor _ p last)
  · have lower := lt_of_lt_of_le hd (Nat.le_mul_of_pos_right d (pow_pos prime.pos e))
    have sq := dvd_mul_of_dvd_left square (t^e)
    have next := prime_lift_test lower prime (dvd_trans (dvd_mul_right t t) sq) kept miss
    have up := full_lift_tower lower prime.pos sq kept next (j-e)
    rwa [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le le] at up

theorem prime_tower_period {d t p : ℕ} (hd : 1<d) (prime : t.Prime) (square : t*t ∣ d)
    (old : ExactPeriod d (0,1) p) (j : ℕ) :
    ExactPeriod (d*t^j) (0,1) (p*t^(j-retentionCutoff d t p)) := by
  let e := retentionCutoff d t p
  have test := tower_retention_test (by omega : 0<d) prime.one_lt old
  have hit := (test e).mpr le_rfl
  have miss : ¬Returns (d*t^e*t) (0,1) p := by
    rw [Nat.mul_assoc,← pow_succ]
    exact fun h => (Nat.not_succ_le_self e) ((test (e+1)).mp h)
  exact tower_period_from_cutoff hd prime square old hit miss j

theorem retention_cutoff_unique {d t p : ℕ} (hd : 0<d) (ht : 1<t) (old : ExactPeriod d (0,1) p) (e : ℕ) :
    (Returns (d*t^e) (0,1) p ∧ ¬Returns (d*t^(e+1)) (0,1) p) ↔ e=retentionCutoff d t p := by
  rw [tower_retention_test hd ht old,tower_retention_test hd ht old]; omega

theorem prime_power_tail {t p : ℕ} (prime : t.Prime) (old : ExactPeriod (t*t) (0,1) p) (j : ℕ) :
    ExactPeriod (t^(j+2)) (0,1) (p*t^(j-retentionCutoff (t*t) t p)) := by
  have ht := prime.one_lt
  have h := prime_tower_period (by nlinarith : 1<t*t) prime (dvd_refl _) old j
  convert h using 1; ring

theorem delayed_doubling_certificate : returnGcd 24=144 ∧ retentionCutoff 12 2 24=2 := by decide

theorem delayed_doubling_example (j : ℕ) : ExactPeriod (12*2^j) (0,1) (24*2^(j-2)) := by
  simpa only [delayed_doubling_certificate.2] using
    prime_tower_period (d:=12) (t:=2) (by decide) (by decide) (by decide) pisano_twelve j

theorem seed_return_gcd {d : ℕ} (hd : 0<d) (x : Pair) (m n : ℕ) :
    Returns d x (m.gcd n) ↔ Returns d x m ∧ Returns d x n := by
  obtain ⟨p,_,_,test⟩ := bounded_exact_period d hd x
  unfold Returns
  rw [test,test,test]
  exact Nat.dvd_gcd_iff

theorem return_gcd_index_divides {m n : ℕ} (div : m ∣ n) : returnGcd m ∣ returnGcd n := by
  obtain ⟨k,rfl⟩ := div
  apply (return_gcd_test ..).mp
  exact return_multiple _ _ m k ((return_gcd_test ..).mpr (dvd_refl _))

theorem return_gcd_strong (m n : ℕ) : returnGcd (m.gcd n)=(returnGcd m).gcd (returnGcd n) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (return_gcd_index_divides (Nat.gcd_dvd_left ..))
      (return_gcd_index_divides (Nat.gcd_dvd_right ..))
  · let d := (returnGcd m).gcd (returnGcd n)
    by_cases pos : 0<d
    · apply (return_gcd_test d _).mp
      exact (seed_return_gcd pos (0,1) m n).mpr
        ⟨(return_gcd_test ..).mpr (Nat.gcd_dvd_left ..),(return_gcd_test ..).mpr (Nat.gcd_dvd_right ..)⟩
    · have both := Nat.gcd_eq_zero_iff.mp (show (returnGcd m).gcd (returnGcd n)=0 from Nat.eq_zero_of_not_pos pos)
      have zero (k : ℕ) (h : returnGcd k=0) : k=0 := by
        by_contra! nk; have := return_gcd_positive (Nat.pos_of_ne_zero nk); omega
      rw [zero m both.1,zero n both.2]
      decide

theorem odd_return_gcd (k : ℕ) : returnGcd (2*k+1) = if 3 ∣ 2*k+1 then 2 else 1 := by
  let n := 2*k+1
  let g := returnGcd n
  have ret : Returns g (0,1) n := (return_gcd_test ..).mpr (dvd_refl _)
  have dbl : Returns g (0,1) (n*2) := return_multiple _ _ n 2 ret
  have div : g ∣ 2 := odd_hit_double_obstruction g k (Nat.gcd_dvd_left ..) dbl
  have cap := Nat.le_of_dvd (by decide : 0<2) div
  have pos : 0<g := return_gcd_positive (by dsimp [n]; omega)
  have two : 2 ∣ g ↔ 3 ∣ n := (return_gcd_test 2 n).symm.trans (pisano_two.2 n)
  change g = if 3 ∣ n then 2 else 1
  split <;> omega


/-- It suffices to exclude return indices covering every proper divisor of p. -/
theorem divisor_cover_period_test {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (x : Pair)
    (cut : ℕ → Prop) (small : ∀ k, cut k → 0 < k ∧ k < p)
    (cover : ∀ r, r ∣ p → r < p → ∃ k, cut k ∧ r ∣ k) :
    ExactPeriod d x p ↔ Returns d x p ∧ ∀ k, cut k → ¬ Returns d x k := by
  constructor
  · intro h
    refine ⟨(h.2 p).2 (dvd_refl _), fun k hk hit => ?_⟩
    exact (small k hk).2.not_ge (Nat.le_of_dvd (small k hk).1 ((h.2 k).1 hit))
  · rintro ⟨hit,miss⟩
    obtain ⟨r,hr,_,test⟩ := bounded_exact_period d hd x
    have div := (test p).1 hit
    have eq : r=p := by
      by_contra ne
      obtain ⟨k,hk,rk⟩ := cover r div (lt_of_le_of_ne (Nat.le_of_dvd hp div) ne)
      exact miss k hk ((test k).2 rk)
    exact eq ▸ (show ExactPeriod d x r from ⟨hr,test⟩)

/-- For each prime factor t of p, only the index p/t needs testing. -/
theorem prime_index_period_test {d p : ℕ} (hd : 0<d) (hp : 0<p) (x : Pair) :
    ExactPeriod d x p ↔ Returns d x p ∧ ∀ k t, t.Prime → p=k*t → ¬Returns d x k := by
  let cut := fun k : ℕ => ∃ t : ℕ, t.Prime ∧ p=k*t
  have small (k : ℕ) (h : cut k) : 0<k ∧ k<p := by
    obtain ⟨t,ht,eq⟩ := h
    have := ht.one_lt
    constructor <;> nlinarith
  have cover (r : ℕ) (div : r ∣ p) (lt : r<p) : ∃ k, cut k ∧ r ∣ k := by
    obtain ⟨s,eq⟩ := div
    obtain ⟨t,ht,w,hw⟩ := Nat.exists_prime_and_dvd (show s≠1 by rintro rfl; omega)
    exact ⟨r*w,⟨t,ht,by rw [eq,hw]; ring⟩,dvd_mul_right ..⟩
  rw [divisor_cover_period_test hd hp x cut small cover]
  grind only

theorem inverse_period_sieve {d p : ℕ} (hd : 0<d) (hp : 0<p) :
    ExactPeriod d (0,1) p ↔ d ∣ returnGcd p ∧ ∀ k t, t.Prime → p=k*t → ¬d ∣ returnGcd k := by
  simp only [prime_index_period_test hd hp,return_gcd_test]

theorem period_modulus_interval {a b p : ℕ} (per : ExactPeriod a (0,1) p)
    (ab : a ∣ b) (upper : b ∣ returnGcd p) : ExactPeriod b (0,1) p :=
  (period_retained_iff (0,1) ab per).2 ((return_gcd_test ..).2 upper)

theorem maximal_period_modulus {d p : ℕ} (per : ExactPeriod d (0,1) p) :
    d ∣ returnGcd p ∧ ExactPeriod (returnGcd p) (0,1) p := by
  have fac := (return_gcd_test ..).1 ((per.2 p).2 (dvd_refl _))
  exact ⟨fac,period_modulus_interval per fac (dvd_refl _)⟩

theorem realizable_period_test {p : ℕ} (hp : 0<p) :
    (∃ d, 0<d ∧ ExactPeriod d (0,1) p) ↔
      ∀ k t, t.Prime → p=k*t → returnGcd k ≠ returnGcd p := by
  have pos := return_gcd_positive hp
  have crit := inverse_period_sieve pos hp
  constructor
  · rintro ⟨d,_,per⟩ k t ht eq same
    exact (crit.1 (maximal_period_modulus per).2).2 k t ht eq (same ▸ dvd_refl _)
  · intro different
    refine ⟨_,pos,crit.2 ⟨dvd_refl _,fun k t ht eq back => ?_⟩⟩
    exact different k t ht eq (Nat.dvd_antisymm (return_gcd_index_divides ⟨t,eq⟩) back)

theorem period_24_seed_test {d : ℕ} (hd : 0<d) (x : Pair) :
    ExactPeriod d x 24 ↔ Returns d x 24 ∧ ¬Returns d x 12 ∧ ¬Returns d x 8 := by
  let cut := fun k : ℕ => k=12 ∨ k=8
  have cover (r : ℕ) (div : r ∣ 24) (lt : r<24) : ∃ k, cut k ∧ r ∣ k := by
    have test : ∀ i : Fin 24, i.val ∣ 24 → i.val ∣ 12 ∨ i.val ∣ 8 := by decide
    rcases test ⟨r,lt⟩ div with h | h
    · exact ⟨12,Or.inl rfl,h⟩
    · exact ⟨8,Or.inr rfl,h⟩
  rw [divisor_cover_period_test hd (by decide : 0<24) x cut (by rintro k (rfl|rfl) <;> decide) cover]
  dsimp [cut]
  grind only

theorem period_24_divisors {d : ℕ} (hd : 0<d) :
    ExactPeriod d (0,1) 24 ↔ d ∣ 144 ∧ ¬d ∣ 8 ∧ ¬d ∣ 3 := by
  simp only [period_24_seed_test hd,return_gcd_test,delayed_doubling_certificate.1,
    show returnGcd 12=8 by decide,show returnGcd 8=3 by decide]

theorem period_24_classification {d : ℕ} (hd : 0<d) :
    ExactPeriod d (0,1) 24 ↔ d ∈ [6,9,12,16,18,24,36,48,72,144] := by
  rw [period_24_divisors hd]
  have table : ∀ i : Fin 145, (i.val ∣ 144 ∧ ¬i.val ∣ 8 ∧ ¬i.val ∣ 3) ↔
      i.val ∈ [6,9,12,16,18,24,36,48,72,144] := by decide
  by_cases h : d<145
  · exact table ⟨d,h⟩
  · have miss : ¬d ∣ 144 := fun v => h (by have := Nat.le_of_dvd (by decide : 0<144) v; omega)
    simp [miss,List.mem_cons]; omega

theorem odd_period_pairs {d k : ℕ} (hd : 0<d) :
    ExactPeriod d (0,1) (2*k+1) ↔ (d=1 ∧ k=0) ∨ (d=2 ∧ k=1) := by
  have one : ExactPeriod 1 (0,1) 1 := (seed_period_one_iff ..).2 (by decide)
  constructor
  · intro per
    have fac := (maximal_period_modulus per).1
    have bound := Nat.le_of_dvd (return_gcd_positive (n:=2*k+1) (by omega)) fac
    rw [odd_return_gcd] at bound
    have cases : d=1 ∨ d=2 := by split at bound <;> omega
    rcases cases with rfl | rfl
    · have := exact_period_unique per one
      exact Or.inl ⟨rfl,by omega⟩
    · have := exact_period_unique per pisano_two
      exact Or.inr ⟨rfl,by omega⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact one
    · exact pisano_two

private theorem basis_half_state (n : ℕ) :
    orbit next (1,0) n=(Nat.fib (n+1)-Nat.fib n,Nat.fib n) := by
  cases n with
  | zero => rfl
  | succ n =>
    have idx : n+1=1+n := by omega
    conv_lhs => rw [idx,orbit_add]
    change orbit next (0,1) n=_
    rw [fib_pair,@Nat.fib_add_two n]; simp

private theorem half_seed_state (x : Pair) (n : ℕ) :
    orbit next x n=seedAction x (Nat.fib (n+1)-Nat.fib n,Nat.fib n) := by
  have id : seedAction x (1,0)=x := by cases x; simp [seedAction]
  simpa only [id,basis_half_state] using seed_superposition x (1,0) n

theorem lucas_half_trace (n : ℕ) :
    (orbit next (2,1) n).1=2*Nat.fib (n+1)-Nat.fib n := by
  rw [half_seed_state]; simp only [seedAction]
  have := Nat.fib_mono (by omega : n ≤ n+1)
  omega

theorem doubling_coordinates (n : ℕ) :
    Nat.fib (2*n)=Nat.fib n*(orbit next (2,1) n).1 ∧
    Nat.fib (2*n+1)=Nat.fib (n+1)^2+Nat.fib n^2 := by
  rw [lucas_half_trace]
  exact ⟨Nat.fib_two_mul n,Nat.fib_two_mul_add_one n⟩
private theorem even_return_factor (a b : ℕ) (ab : a ≤ b) (cass : b^2=a*(a+b)+1) :
    (2*b-a).gcd (b+2*a)=1 := by
  let g := (2*b-a).gcd (b+2*a)
  have d₁ : g ∣ a*(2*b-a) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  have d₂ : g ∣ (b-a)*(b+2*a) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
  obtain ⟨c,h⟩ := Nat.exists_eq_add_of_le ab
  have eq : (b-a)*(b+2*a)=a*(2*b-a)+1 := by
    have x : b-a=c := by omega
    have y : 2*b-a=a+2*c := by omega
    rw [x,y]; nlinarith [h,cass]
  rw [eq] at d₂
  exact Nat.dvd_one.mp ((Nat.dvd_add_right d₁).mp d₂)

theorem return_gcd_four_mul (k : ℕ) : returnGcd (2*(2*k))=Nat.fib (2*k) := by
  let n := 2*k
  let a := Nat.fib n
  let b := Nat.fib (n+1)
  have cass : b^2=a*(a+b)+1 := by
    simpa only [@Nat.fib_add_two (2*k)] using (cassini_even_odd k).1
  have ab : a ≤ b := Nat.fib_mono (by omega : n ≤ n+1)
  have eq : b^2+a^2-1=a*(b+2*a) := by
    have : b^2+a^2=a*(b+2*a)+1 := by nlinarith
    omega
  change (Nat.fib (2*n)).gcd (Nat.fib (2*n+1)-1)=a
  rw [Nat.fib_two_mul n,Nat.fib_two_mul_add_one n]
  change (a*(2*b-a)).gcd (b^2+a^2-1)=a
  rw [eq,Nat.gcd_mul_left,even_return_factor a b ab cass,Nat.mul_one]

theorem return_gcd_four_plus_two (k : ℕ) :
    returnGcd (2*(2*k+1))=(orbit next (2,1) (2*k+1)).1 := by
  let n := 2*k+1
  let a := Nat.fib n
  let b := Nat.fib (n+1)
  let l := 2*b-a
  have cass : a*(a+b)=b^2+1 := by
    simpa only [@Nat.fib_add_two (2*k+1)] using (cassini_even_odd k).2
  have ab : a ≤ b := Nat.fib_mono (by omega : n ≤ n+1)
  have balance : l+a=2*b := by dsimp [l]; omega
  have eq : b^2+a^2-1=b*l := by
    have : b^2+a^2=b*l+1 := by nlinarith [congrArg (b*·) balance]
    omega
  rw [lucas_half_trace]
  change (Nat.fib (2*n)).gcd (Nat.fib (2*n+1)-1)=l
  rw [Nat.fib_two_mul n,Nat.fib_two_mul_add_one n]
  change (a*l).gcd (b^2+a^2-1)=l
  rw [eq,Nat.gcd_mul_right,(show a.gcd b=1 from Nat.fib_coprime_fib_succ n)]
  simp

/-- The largest return modulus at a positive index, evaluated at half the index on even inputs. -/
def halfReturnFactor (n : ℕ) : ℕ :=
  if n%2=1 then (if 3 ∣ n then 2 else 1)
  else if n/2%2=0 then Nat.fib (n/2) else (orbit next (2,1) (n/2)).1

theorem return_gcd_closed_form (n : ℕ) : returnGcd n=halfReturnFactor n := by
  by_cases odd : n%2=1
  · obtain ⟨k,h⟩ : ∃k,n=2*k+1 := ⟨n/2,by omega⟩
    rw [h,odd_return_gcd]; simp [halfReturnFactor,← h,odd]
  · let k:=n/4
    by_cases half : n/2%2=0
    · have h : n=2*(2*k) := by dsimp [k]; omega
      have hn : n/2=2*k := by omega
      simp only [halfReturnFactor,ite_eq_right odd,ite_eq_left half]
      rw [hn,← return_gcd_four_mul,h]
    · have h : n=2*(2*k+1) := by dsimp [k]; omega
      have hn : n/2=2*k+1 := by omega
      simp only [halfReturnFactor,ite_eq_right odd,ite_eq_right half]
      rw [hn,← return_gcd_four_plus_two,h]

theorem half_index_return_test (d n : ℕ) : Returns d (0,1) n ↔ d ∣ halfReturnFactor n := by
  rw [return_gcd_test,return_gcd_closed_form]

theorem first_half_period_test {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (x : Pair)
    (hit : Returns d x (2*n)) (miss : ∀r, 0 < r → r ≤ n → ¬Returns d x r) : ExactPeriod d x (2*n) := by
  obtain ⟨r,hr,_,test⟩ := bounded_exact_period d hd x
  obtain ⟨q,hq⟩ := (test (2*n)).1 hit
  have eq : r=2*n := by
    by_contra ne
    have h : 2 ≤ q := by by_contra! small; interval_cases q <;> simp_all
    exact miss r hr (by nlinarith) ((test r).2 (dvd_refl _))
  exact eq ▸ (show ExactPeriod d x r from ⟨hr,test⟩)

private theorem fib_reject_early {d i n : ℕ} (hi : 0 < i) (lt : i < n) (hn : 3 ≤ n) (le : Nat.fib n ≤ d) :
    ¬Returns d (0,1) i := by
  intro ret
  have f := dvd_trans ((return_gcd_test ..).1 ret) (Nat.gcd_dvd_left (Nat.fib i) _)
  have fi := Nat.le_of_dvd (Nat.fib_pos.mpr hi) f
  have strict : Nat.fib i < Nat.fib n := by
    obtain ⟨m,rfl⟩ : ∃m,n=m+3 := ⟨n-3,by omega⟩
    have mpos := Nat.fib_pos.mpr (by omega : 0 < m+1)
    have mono := Nat.fib_mono (by omega : i ≤ m+2)
    rw [@Nat.fib_add_two (m+1)]
    change Nat.fib i < Nat.fib (m+1)+Nat.fib (m+2)
    omega
  omega

theorem fibonacci_half_exact_period (k : ℕ) (hk : 2 ≤ k) :
    ExactPeriod (Nat.fib (2*k)) (0,1) (2*(2*k)) := by
  let n:=2*k
  have hn : 4 ≤ n := by dsimp [n]; omega
  have pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  apply first_half_period_test pos (by omega : 0 < n) _ ((return_gcd_test ..).2 (by rw [return_gcd_four_mul]))
  intro r hr le
  rcases lt_or_eq_of_le le with lt | rfl
  · exact fib_reject_early hr lt (by omega) (le_refl _)
  · intro ret
    have div := dvd_trans ((return_gcd_test ..).1 ret) (Nat.gcd_dvd_right (Nat.fib n) _)
    have bad (m : ℕ) (eq : n=m+4) : False := by
      rw [eq] at div
      have large : 2 ≤ Nat.fib (m+3) := by change Nat.fib 3 ≤ _; exact Nat.fib_mono (by omega)
      have prev := Nat.fib_pos.mpr (by omega : 0 < m+2)
      have e : Nat.fib (m+4+1)-1=Nat.fib (m+4)+(Nat.fib (m+3)-1) := by
        rw [@Nat.fib_add_two (m+3)]
        change Nat.fib (m+3)+Nat.fib (m+4)-1=_
        omega
      rw [e] at div
      have gap := Nat.le_of_dvd (by omega : 0 < Nat.fib (m+3)-1) ((Nat.dvd_add_right (dvd_refl _)).mp div)
      change Nat.fib (m+4) ≤ Nat.fib (m+3)-1 at gap
      rw [@Nat.fib_add_two (m+2)] at gap
      change Nat.fib (m+2)+Nat.fib (m+3) ≤ Nat.fib (m+3)-1 at gap
      omega
    exact bad (n-4) (by omega)

theorem lucas_half_exact_period (k : ℕ) (hk : 1 ≤ k) :
    ExactPeriod (orbit next (2,1) (2*k+1)).1 (0,1) (2*(2*k+1)) := by
  let n:=2*k+1
  have hn : 3 ≤ n := by dsimp [n]; omega
  have grow : Nat.fib n < Nat.fib (n+1) := by
    obtain ⟨m,eq⟩ : ∃m,n=m+2 := ⟨n-2,by omega⟩
    rw [eq,@Nat.fib_add_two (m+1)]
    change Nat.fib (m+2) < Nat.fib (m+1)+Nat.fib (m+2)
    have := Nat.fib_pos.mpr (by omega : 0 < m+1); omega
  have big : Nat.fib n < (orbit next (2,1) n).1 := by rw [lucas_half_trace]; omega
  apply first_half_period_test (by omega : 0 < (orbit next (2,1) n).1) (by omega : 0 < n) _
    ((return_gcd_test ..).2 (by rw [return_gcd_four_plus_two]))
  intro r hr le hit
  have div := dvd_trans ((return_gcd_test ..).1 hit) (Nat.gcd_dvd_left (Nat.fib r) _)
  have bound := Nat.le_of_dvd (Nat.fib_pos.mpr hr) div
  have mono := Nat.fib_mono le
  omega

theorem fibonacci_period_spectrum {p : ℕ} :
    (∃ d, 0 < d ∧ ExactPeriod d (0,1) p) ↔ p=1 ∨ p=3 ∨ (6 ≤ p ∧ 2 ∣ p) := by
  constructor
  · rintro ⟨d,hd,per⟩
    have hp := per.1
    by_cases odd : p%2=1
    · obtain ⟨k,rfl⟩ : ∃k,p=2*k+1 := ⟨p/2,by omega⟩
      rcases (odd_period_pairs hd).1 per with h|h <;> omega
    · have no (v : ℕ) (eq : p=v) (val : returnGcd v=1) : p=1 := by
        have fac := (maximal_period_modulus per).1
        rw [eq,val] at fac
        have one := Nat.dvd_one.mp fac
        subst d
        exact exact_period_unique per ((seed_period_one_iff ..).2 (by decide))
      have h2 : p≠2 := fun e => by have := no 2 e (by decide); omega
      have h4 : p≠4 := fun e => by have := no 4 e (by decide); omega
      omega
  · rintro (rfl|rfl|⟨hp,h⟩)
    · exact ⟨1,by decide,(seed_period_one_iff ..).2 (by decide)⟩
    · exact ⟨2,by decide,pisano_two⟩
    · let k:=p/4
      by_cases half : p%4=0
      · have eq : p=2*(2*k) := by dsimp [k]; omega
        exact ⟨_,Nat.fib_pos.mpr (by dsimp [k]; omega),eq ▸ fibonacci_half_exact_period k (by dsimp [k]; omega)⟩
      · have eq : p=2*(2*k+1) := by dsimp [k]; omega
        have per := lucas_half_exact_period k (by dsimp [k]; omega)
        have pos := return_gcd_positive (n:=2*(2*k+1)) (by omega)
        rw [return_gcd_four_plus_two] at pos
        exact ⟨_,pos,eq ▸ per⟩
theorem lucas_return_off_four {d n : ℕ} (hd : 0 < d) (off : ¬4 ∣ n) :
    Returns d (2,1) n ↔ Returns d (0,1) n := by
  constructor
  · intro hit
    have nofive : ¬5 ∣ d := fun div =>
      off ((lucas_period_five.2 n).1 (return_project div (2,1) n hit))
    have cop := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr nofive
    exact (lucas_return_coprime_five hd cop.symm n).1 hit
  · intro hit; exact (fib_return_universal d n).1 hit (2,1)

theorem lucas_four_step_coordinates (k : ℕ) :
    orbit next (2,1) (4*k) =
      (2+5*Nat.fib (2*k)*Nat.fib (2*k),1+5*Nat.fib (2*k)*Nat.fib (2*k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a:=Nat.fib (2*k)
    let b:=Nat.fib (2*k+1)
    have cass : b^2=a*(a+b)+1 := by
      simpa only [@Nat.fib_add_two (2*k)] using (cassini_even_odd k).1
    rw [show 4*(k+1)=4*k+4 by ring,orbit_add,ih,show 2*(k+1)=2*k+2 by ring]
    simp only [@Nat.fib_add_two (2*k+1),@Nat.fib_add_two (2*k)]
    change next (next (next (next (2+5*a*a,1+5*a*b))))=_
    change _=(2+5*(a+b)*(a+b),1+5*(a+b)*(b+(a+b)))
    apply Prod.ext <;> simp only [next] <;> nlinarith [cass]

theorem lucas_return_at_four (d k : ℕ) :
    Returns d (2,1) (4*k) ↔ d ∣ 5*Nat.fib (2*k) := by
  let a:=Nat.fib (2*k)
  let b:=Nat.fib (2*k+1)
  have cancel (c z : ℕ) : (c+z)%d=c%d ↔ d ∣ z := by
    change c+z ≡ c [MOD d] ↔ _
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by omega : c ≤ c+z),Nat.add_sub_cancel_left]
  unfold Returns
  rw [← residue_orbit,lucas_four_step_coordinates]
  change ((2+5*a*a)%d,(1+5*a*b)%d)=(2%d,1%d) ↔ _
  rw [Prod.mk.injEq,cancel,cancel,← Nat.dvd_gcd_iff,Nat.gcd_mul_left,
    (show a.gcd b=1 from Nat.fib_coprime_fib_succ _),Nat.mul_one]

def lucasReturnFactor (n : ℕ) := if 4 ∣ n then 5*returnGcd n else returnGcd n

theorem lucas_return_factor_test {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Returns d (2,1) n ↔ d ∣ lucasReturnFactor n := by
  by_cases four : 4 ∣ n
  · obtain ⟨k,eq⟩ := four
    have g : returnGcd n=Nat.fib (2*k) := by
      simpa only [show 2*(2*k)=n by omega] using return_gcd_four_mul k
    rw [lucasReturnFactor,ite_eq_left ⟨k,eq⟩,g,eq,lucas_return_at_four]
  · simp only [lucasReturnFactor,ite_eq_right four,lucas_return_off_four hd four,return_gcd_test]

theorem lucas_fivefold_return_iff {a : ℕ} (ha : 0<a) (n : ℕ) :
    Returns (5*a) (2,1) n ↔ 4 ∣ n ∧ Returns a (0,1) n := by
  by_cases four : 4 ∣ n
  · simp [lucas_return_factor_test (by omega : 0<5*a),lucasReturnFactor,four,return_gcd_test,Nat.mul_dvd_mul_iff_left (by decide : 0<5)]
  · have miss (hit : Returns (5*a) (2,1) n) := four ((lucas_period_five.2 n).1
        (return_project (dvd_mul_right 5 a) _ n hit))
    tauto

theorem lucas_fivefold_period_formula {a p : ℕ} (ha : 0<a) (per : ExactPeriod a (0,1) p) :
    ExactPeriod (5*a) (2,1) (Nat.lcm 4 p) := by
  refine ⟨Nat.lcm_pos (by decide) per.1,fun n => ?_⟩
  rw [lucas_fivefold_return_iff ha,per.2,Nat.lcm_dvd_iff]

theorem lucas_period_off_four {d p : ℕ} (hd : 0<d) (off : ¬4 ∣ p) :
    ExactPeriod d (2,1) p ↔ ExactPeriod d (0,1) p := by
  obtain ⟨q,hq,_,ft⟩ := bounded_exact_period d hd (0,1)
  obtain ⟨r,hr,_,lt⟩ := bounded_exact_period d hd (2,1)
  have fib : ExactPeriod d (0,1) q := ⟨hq,ft⟩
  have luc : ExactPeriod d (2,1) r := ⟨hr,lt⟩
  have div := seed_period_divides_pisano fib luc
  have same (offr : ¬4 ∣ r) : q=r := Nat.dvd_antisymm ((ft r).1
    ((lucas_return_off_four hd offr).1 ((lt r).2 (dvd_refl r)))) div
  constructor
  · intro per
    have e := exact_period_unique luc per
    have eq := same (e ▸ off)
    exact (eq.trans e) ▸ fib
  · intro per
    have e := exact_period_unique fib per
    have eq := same (fun bad => off (e ▸ dvd_trans bad div))
    exact (eq.symm.trans e) ▸ luc

theorem lucas_inverse_period_sieve {d p : ℕ} (hd : 0<d) (hp : 0<p) :
    ExactPeriod d (2,1) p ↔ d ∣ lucasReturnFactor p ∧
      ∀ k t, t.Prime → p=k*t → ¬d ∣ lucasReturnFactor k := by
  simp only [prime_index_period_test hd hp,lucas_return_factor_test hd]

theorem lucas_fourfold_witness (k : ℕ) (hk : 2 ≤ k) :
    ExactPeriod (5*Nat.fib (2*k)) (2,1) (4*k) := by
  have pos := Nat.fib_pos.mpr (by omega : 0 < 2*k)
  have per := lucas_fivefold_period_formula pos (fibonacci_half_exact_period k hk)
  have cut : 4 ∣ 2*(2*k) := ⟨k,by ring⟩
  rw [Nat.lcm_eq_right cut] at per
  simpa only [show 2*(2*k)=4*k by ring] using per

theorem lucas_period_spectrum {p : ℕ} :
    (∃d, 0<d ∧ ExactPeriod d (2,1) p) ↔ p=1 ∨ p=3 ∨ (4≤p ∧ 2 ∣ p) := by
  by_cases four : 4 ∣ p
  · constructor
    · rintro ⟨d,_,per⟩
      have := per.1
      omega
    · intro ok
      obtain ⟨k,rfl⟩ := four
      by_cases one : k=1
      · subst k; exact ⟨5,by decide,lucas_period_five⟩
      · have hk : 2 ≤ k := by omega
        have pos := Nat.fib_pos.mpr (by omega : 0<2*k)
        exact ⟨_,(by omega : 0<5*Nat.fib (2*k)),lucas_fourfold_witness k hk⟩
  · have equiv : (∃d, 0<d ∧ ExactPeriod d (2,1) p) ↔ ∃d, 0<d ∧ ExactPeriod d (0,1) p := by
      constructor <;> rintro ⟨d,hd,per⟩
      · exact ⟨d,hd,(lucas_period_off_four hd four).1 per⟩
      · exact ⟨d,hd,(lucas_period_off_four hd four).2 per⟩
    rw [equiv,fibonacci_period_spectrum]
    omega

theorem lucas_period_24_divisors {d : ℕ} (hd : 0<d) :
    ExactPeriod d (2,1) 24 ↔ d ∣ 720 ∧ ¬d ∣ 40 ∧ ¬d ∣ 15 := by
  simp only [period_24_seed_test hd,lucas_return_factor_test hd,
    show lucasReturnFactor 24=720 by decide,show lucasReturnFactor 12=40 by decide,
    show lucasReturnFactor 8=15 by decide]

set_option maxRecDepth 8192 in
theorem lucas_period_24_classification {d : ℕ} (hd : 0<d) :
    ExactPeriod d (2,1) 24 ↔ d ∈ [6,9,12,16,18,24,30,36,45,48,60,72,80,90,120,144,180,240,360,720] := by
  let keep := fun i : ℕ => decide (i ∣ 720 ∧ ¬i ∣ 40 ∧ ¬i ∣ 15)
  have table : (List.range 721).filter keep=[6,9,12,16,18,24,30,36,45,48,60,72,80,90,120,144,180,240,360,720] := by decide
  rw [lucas_period_24_divisors hd,← table,List.mem_filter,List.mem_range]
  simp only [keep,decide_eq_true_eq]
  exact ⟨fun h => ⟨by have := Nat.le_of_dvd (by decide : 0<720) h.1; omega,h⟩,And.right⟩

/-- The content of a pair is the gcd of its two coordinates. -/
def seedContent (x : Pair) : ℕ := x.1.gcd x.2

theorem seed_content_orbit (x : Pair) (n : ℕ) : seedContent (orbit next x n) = seedContent x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, ← ih]
    simp [seedContent,next,Nat.gcd_comm]

/-- The factor contributed by the starting pair at a multiple of four steps. -/
def seedWeight (x : Pair) : ℕ := (x.1+3*x.2).gcd (5*x.2)

private theorem content_lucas_action (a b : ℕ) : seedContent (seedAction (2,1) (a,b)) = seedWeight (a,b) := by
  change (2*a+1*b).gcd (1*a+(2+1)*b) = _
  simp only [one_mul,seedWeight]
  apply Nat.dvd_antisymm
  · let g := (2*a+b).gcd (a+3*b)
    have x : g ∣ 2*a+b := Nat.gcd_dvd_left ..
    have y : g ∣ a+3*b := Nat.gcd_dvd_right ..
    refine Nat.dvd_gcd y ((Nat.dvd_add_right x).mp ?_)
    simpa only [show 2*a+b+5*b=2*(a+3*b) by ring] using (dvd_mul_of_dvd_right y 2)
  · let g := (a+3*b).gcd (5*b)
    have x : g ∣ a+3*b := Nat.gcd_dvd_left ..
    have y : g ∣ 5*b := Nat.gcd_dvd_right ..
    refine Nat.dvd_gcd ((Nat.dvd_add_right y).mp ?_) x
    simpa only [show 5*b+(2*a+b)=2*(a+3*b) by ring] using (dvd_mul_of_dvd_right x 2)

private theorem seed_double_odd_identity (a b u v : ℕ) (cass : v*v=u*(u+v)+1) :
    seedAction (seedAction (a,b) (u,v)) (u,v) =
    seedSum (a,b) (scalePair (2*u+v) (seedAction (a,b) (u,v))) := by
  apply Prod.ext <;> simp only [seedAction,seedSum,scalePair]
  · linear_combination a*cass
  · linear_combination b*cass

private theorem seed_double_even_identity (a b u v : ℕ) (cass : u*(u+v)=v*v+1) :
    next (seedAction (seedAction (a,b) (u,v)) (u,v)) =
    seedSum (next (a,b)) (scalePair v (seedAction (seedAction (2,1) (a,b)) (u,v))) := by
  apply Prod.ext <;> simp only [seedAction,seedSum,scalePair,next]
  · linear_combination b*cass
  · linear_combination (a+b)*cass

private theorem seed_shift_return (d n s : ℕ) (x z : Pair)
    (state : orbit next x n = seedSum x (scalePair s z)) :
    Returns d x n ↔ d ∣ s*seedContent z := by
  rw [returns_coords,state]
  have cancel (a v : ℕ) : a+s*v ≡ a [MOD d] ↔ d ∣ s*v := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by omega : a≤a+s*v)]
    simp
  simp only [seedSum,scalePair,cancel,seedContent,← Nat.gcd_mul_left,Nat.dvd_gcd_iff]

theorem seed_return_four_plus_two (d k : ℕ) (x : Pair) :
    Returns d x (2*(2*k+1)) ↔ d ∣ (orbit next (2,1) (2*k+1)).1 * seedContent x := by
  obtain ⟨a,b⟩ := x
  let m := 2*k+1
  let v := Nat.fib m
  let u := Nat.fib (m+1)-v
  have add : u+v=Nat.fib (m+1) := Nat.sub_add_cancel (Nat.fib_mono (by omega))
  have cass : v*v=u*(u+v)+1 := by
    have h := (cassini_even_odd k).2
    change v*Nat.fib (m+2)=Nat.fib (m+1)^2+1 at h
    rw [@Nat.fib_add_two m,← add] at h
    change v*(v+(u+v))=(u+v)^2+1 at h
    nlinarith only [h]
  have trace : (orbit next (2,1) m).1=2*u+v := by rw [lucas_half_trace,← add]; dsimp [v]; omega
  rw [trace,← seed_content_orbit (a,b) m]
  apply seed_shift_return
  rw [two_mul m,orbit_add]
  simp only [half_seed_state]
  exact seed_double_odd_identity a b u v cass

theorem seed_return_four_mul (d k : ℕ) (x : Pair) :
    Returns d x (2*(2*k)) ↔ d ∣ Nat.fib (2*k) * seedWeight x := by
  obtain ⟨a,b⟩ := x
  let m := 2*k
  let v := Nat.fib m
  let u := Nat.fib (m+1)-v
  have add : u+v=Nat.fib (m+1) := Nat.sub_add_cancel (Nat.fib_mono (by omega))
  have cass : u*(u+v)=v*v+1 := by
    have h := (cassini_even_odd k).1
    change Nat.fib (m+1)^2=v*Nat.fib (m+2)+1 at h
    rw [@Nat.fib_add_two m,← add] at h
    change (u+v)^2=v*(v+(u+v))+1 at h
    nlinarith only [h]
  rw [← return_advance_iff,← content_lucas_action,← seed_content_orbit (seedAction (2,1) (a,b)) m]
  apply seed_shift_return
  rw [orbit_commutes next next (fun _ => rfl),two_mul m,orbit_add]
  simp only [half_seed_state]
  exact seed_double_even_identity a b u v cass

theorem seed_weight_divides (a b : ℕ) : seedWeight (a,b) ∣ 5*a.gcd b := by
  let w := seedWeight (a,b)
  have left : w ∣ a+3*b := Nat.gcd_dvd_left ..
  have right : w ∣ 5*b := Nat.gcd_dvd_right ..
  rw [← Nat.gcd_mul_left]
  refine Nat.dvd_gcd ((Nat.dvd_add_right (dvd_mul_of_dvd_right right 3)).mp ?_) right
  simpa only [show 3*(5*b)+5*a=5*(a+3*b) by ring] using (dvd_mul_of_dvd_right left 5)

theorem seed_weight_five_iff (a b : ℕ) : 5 ∣ seedWeight (a,b) ↔ a ≡ 2*b [MOD 5] := by
  change 5 ∣ (a+3*b).gcd (5*b) ↔ _
  rw [Nat.dvd_gcd_iff]
  simp only [Nat.ModEq,Nat.dvd_iff_mod_eq_zero]
  omega

theorem primitive_seed_weight {a b : ℕ} (cop : a.gcd b=1) :
    seedWeight (a,b) = if a ≡ 2*b [MOD 5] then 5 else 1 := by
  have div := seed_weight_divides a b
  rw [cop,Nat.mul_one] at div
  have opts := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp div
  simp only [← seed_weight_five_iff]
  rcases opts with h|h <;> simp [h]

theorem seed_period_24_divisors {d : ℕ} (hd : 0<d) (x : Pair) :
    ExactPeriod d x 24 ↔ d ∣ 144*seedWeight x ∧ ¬d ∣ 8*seedWeight x ∧ ¬d ∣ 3*seedWeight x := by
  rw [period_24_seed_test hd,seed_return_four_mul d 6,seed_return_four_mul d 3,seed_return_four_mul d 2]
  rfl

theorem seed_period_24_largest {a b : ℕ} (nz : a≠0 ∨ b≠0) :
    ExactPeriod (144*seedWeight (a,b)) (a,b) 24 ∧
    ∀ d, 0<d → ExactPeriod d (a,b) 24 → d≤144*seedWeight (a,b) := by
  have pos : 0<seedWeight (a,b) := Nat.gcd_pos_of_pos_left _ (by change 0<a+3*b; omega)
  have big : 0<144*seedWeight (a,b) := by omega
  refine ⟨(seed_period_24_divisors big _).mpr ⟨dvd_refl _,?_,?_⟩,fun d hd h =>
    Nat.le_of_dvd big ((seed_period_24_divisors hd _).mp h).1⟩ <;>
    intro h <;> rw [Nat.mul_dvd_mul_iff_right pos] at h <;> revert h <;> decide

/-- Coprime seeds agree at all even steps with one of the two classical seeds. -/
theorem primitive_even_returns (d j : ℕ) {a b : ℕ} (cop : a.gcd b=1) :
    Returns d (a,b) (2*j) ↔ Returns d (if a ≡ 2*b [MOD 5] then (2,1) else (0,1)) (2*j) := by
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  · have idx : j=2*k := by omega
    rw [idx,seed_return_four_mul,seed_return_four_mul,primitive_seed_weight cop]
    split <;> rfl
  · have idx : j=2*k+1 := by omega
    rw [idx,seed_return_four_plus_two,seed_return_four_plus_two]
    change (_ ∣ _ * a.gcd b) ↔ _
    rw [cop]
    split <;> rfl

theorem fourfold_period_from_even_returns {d : ℕ} (hd : 0<d) {x y : Pair}
    (same : ∀ j, Returns d x (2*j) ↔ Returns d y (2*j)) (k : ℕ) :
    ExactPeriod d x (4*k) ↔ ExactPeriod d y (4*k) := by
  have transfer {u v : Pair} (agree : ∀ j, Returns d u (2*j) ↔ Returns d v (2*j))
      (old : ExactPeriod d u (4*k)) : ExactPeriod d v (4*k) := by
    obtain ⟨q,hq,_,test⟩ := bounded_exact_period d hd v
    have per : ExactPeriod d v q := ⟨hq,test⟩
    have div : q ∣ 4*k := by
      apply (per.2 _).mp
      have hit := (old.2 _).mpr (dvd_refl _)
      rw [show 4*k=2*(2*k) by omega] at hit ⊢
      exact (agree _).mp hit
    have twice : 4*k ∣ 2*q := (old.2 _).mp ((agree q).mpr ((per.2 _).mpr (dvd_mul_left q 2)))
    obtain ⟨s,es⟩ := twice
    have eq : q=2*(k*s) := by rw [show 4*k*s=2*(2*(k*s)) by ring] at es; omega
    have full : 4*k ∣ q := by
      apply (old.2 _).mp
      have hit := (per.2 q).mpr (dvd_refl _)
      rw [eq] at hit ⊢
      exact (agree _).mpr hit
    rwa [Nat.dvd_antisymm div full] at per
  exact ⟨transfer same,transfer (fun j => (same j).symm)⟩

theorem primitive_fourfold_period {d a b : ℕ} (hd : 0<d) (cop : a.gcd b=1) (k : ℕ) :
    ExactPeriod d (a,b) (4*k) ↔ ExactPeriod d (if a ≡ 2*b [MOD 5] then (2,1) else (0,1)) (4*k) :=
  fourfold_period_from_even_returns hd (fun j => primitive_even_returns d j cop) k

/-- Take one observation every s steps, with the first observation at time zero. -/
def SampledPeriod (d : ℕ) (x : Pair) (s q : ℕ) : Prop :=
  0<q ∧ ∀ j, Returns d x (s*j) ↔ q ∣ j

theorem orbit_stride {α : Type*} (f : α → α) (x : α) (s j : ℕ) :
    orbit (fun y => orbit f y s) x j = orbit f x (s*j) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih => rw [orbit,ih,Nat.mul_succ,orbit_add]

theorem sampled_return_times {d p : ℕ} {x : Pair} (per : ExactPeriod d x p) (s j : ℕ) :
    Returns d x (s*j) ↔ p/p.gcd s ∣ j := by
  rw [per.2]
  simpa only [Nat.mul_zero,Nat.modEq_zero_iff_dvd] using
    (scaled_congruence (d:=p) (s:=s) (a:=j) (b:=0) per.1)

theorem sampled_period_formula {d p : ℕ} {x : Pair} (per : ExactPeriod d x p) (s q : ℕ) :
    SampledPeriod d x s q ↔ q=p/p.gcd s := by
  let t := p/p.gcd s
  have pos : 0<t := Nat.div_pos (Nat.gcd_le_left s per.1) (Nat.gcd_pos_of_pos_left s per.1)
  constructor
  · intro h
    exact Nat.dvd_antisymm ((h.2 t).mp ((sampled_return_times per s t).mpr (dvd_refl _)))
      ((sampled_return_times per s q).mp ((h.2 q).mpr (dvd_refl _)))
  · rintro rfl
    exact ⟨pos,sampled_return_times per s⟩

theorem sampled_period_spectrum {d p : ℕ} {x : Pair} (per : ExactPeriod d x p) (q : ℕ) :
    (∃ s, 0<s ∧ SampledPeriod d x s q) ↔ q ∣ p := by
  constructor
  · rintro ⟨s,_,h⟩
    rw [(sampled_period_formula per s q).mp h]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left p s)
  · rintro ⟨s,eq⟩
    have pos : 0<s := by have := per.1; by_contra! zero; simp [show s=0 by omega] at eq; omega
    refine ⟨s,pos,(sampled_period_formula per s q).mpr ?_⟩
    rw [eq,Nat.gcd_eq_right (dvd_mul_left s q),Nat.mul_div_cancel _ pos]

/-- The standard starting pair with the same even returns as a coprime pair. -/
def referenceSeed (a b : ℕ) : Pair := if a ≡ 2*b [MOD 5] then (2,1) else (0,1)

theorem primitive_reference_return {d a b n : ℕ} (hd : 0<d) (cop : a.gcd b=1) :
    Returns d (referenceSeed a b) n → Returns d (a,b) n := by
  by_cases even : n%2=0
  · have idx : n=2*(n/2) := by omega
    simpa only [← idx,referenceSeed] using (primitive_even_returns d (n/2) cop).mpr
  · have off : ¬4 ∣ n := by omega
    unfold referenceSeed
    split
    · exact fun hit => (fib_return_universal d n).mp ((lucas_return_off_four hd off).mp hit) (a,b)
    · exact fun hit => (fib_return_universal d n).mp hit (a,b)

theorem primitive_period_bounds {d a b p q : ℕ} (hd : 0<d) (cop : a.gcd b=1)
    (per : ExactPeriod d (a,b) p) (ref : ExactPeriod d (referenceSeed a b) q) :
    p ∣ q ∧ q ∣ 2*p := by
  exact ⟨(per.2 q).mp (primitive_reference_return hd cop ((ref.2 q).mpr (dvd_refl _))),
    (ref.2 _).mp ((primitive_even_returns d p cop).mp ((per.2 _).mpr (dvd_mul_left p 2)))⟩

theorem primitive_period_dichotomy {d a b p q : ℕ} (hd : 0<d) (cop : a.gcd b=1)
    (per : ExactPeriod d (a,b) p) (ref : ExactPeriod d (referenceSeed a b) q) :
    p=q ∨ (q=2*p ∧ p%2=1) := by
  obtain ⟨⟨t,eq⟩,back⟩ := primitive_period_bounds hd cop per ref
  have small : t ∣ 2 := (Nat.mul_dvd_mul_iff_left per.1).mp (by simpa only [← eq,Nat.mul_comm p 2] using back)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp small with one|two
  · exact Or.inl (by simpa [one] using eq.symm)
  · have dbl : q=2*p := by rw [eq,two,Nat.mul_comm]
    refine Or.inr ⟨dbl,?_⟩
    by_contra even
    have idx : p=2*(p/2) := by omega
    have hit := (per.2 p).mpr (dvd_refl _)
    have refHit : Returns d (referenceSeed a b) p := by
      rw [idx] at hit ⊢
      exact (primitive_even_returns d _ cop).mp hit
    have := Nat.le_of_dvd per.1 ((ref.2 p).mp refHit)
    have := per.1
    omega

/-- Only a period congruent to two modulo four can shorten. -/
def midpointPeriod (d : ℕ) (x : Pair) (q : ℕ) : ℕ :=
  if q%4=2 ∧ Returns d x (q/2) then q/2 else q

theorem primitive_midpoint_period {d a b q : ℕ} (hd : 0<d) (cop : a.gcd b=1)
    (ref : ExactPeriod d (referenceSeed a b) q) :
    ExactPeriod d (a,b) (midpointPeriod d (a,b) q) := by
  obtain ⟨p,hp,_,test⟩ := bounded_exact_period d hd (a,b)
  have per : ExactPeriod d (a,b) p := ⟨hp,test⟩
  rcases primitive_period_dichotomy hd cop per ref with rfl | ⟨dbl,odd⟩
  · unfold midpointPeriod
    split
    · rename_i h
      have div := (per.2 _).mp h.2
      have := Nat.le_of_dvd (show 0<p/2 by omega) div
      omega
    · exact per
  · have half : q/2=p := by omega
    have cond : q%4=2 ∧ Returns d (a,b) (q/2) := ⟨by omega,half ▸ (per.2 p).mpr (dvd_refl _)⟩
    rw [midpointPeriod,ite_eq_left cond,half]
    exact per

theorem normalized_midpoint_period {d a b q : ℕ} (hd : 0<d) (nz : a≠0 ∨ b≠0)
    (ref : ExactPeriod (d/d.gcd (a.gcd b)) (referenceSeed (a/(a.gcd b)) (b/(a.gcd b))) q) :
    ExactPeriod d (a,b) (midpointPeriod d (a,b) q) := by
  let g := a.gcd b
  let m := d/d.gcd g
  let x : Pair := (a/g,b/g)
  have pos : 0 < m := Nat.div_pos (Nat.gcd_le_left g hd) (Nat.gcd_pos_of_pos_left g hd)
  have cop : (a/g).gcd (b/g)=1 := by
    rcases nz with ha|hb
    · exact Nat.gcd_div_gcd_div_gcd_of_pos_left (Nat.pos_of_ne_zero ha)
    · exact Nat.gcd_div_gcd_div_gcd_of_pos_right (Nat.pos_of_ne_zero hb)
  have step : Returns d (a,b) (q/2) ↔ Returns m x (q/2) := by
    simpa only [x,g,scalePair,Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)] using return_scaled_seed hd g x (q/2)
  apply (exact_period_primitive_seed hd _).mpr
  change ExactPeriod m x _
  simpa only [midpointPeriod,step] using primitive_midpoint_period pos cop ref

theorem reference_period_off_four {d q : ℕ} (hd : 0<d) (off : ¬4 ∣ q) (a b : ℕ) :
    ExactPeriod d (referenceSeed a b) q ↔ ExactPeriod d (0,1) q := by
  unfold referenceSeed
  split
  · exact lucas_period_off_four hd off
  · rfl

theorem primitive_period_candidates {d a b p f l : ℕ} (hd : 0<d) (cop : a.gcd b=1)
    (per : ExactPeriod d (a,b) p) (fib : ExactPeriod d (0,1) f) (luc : ExactPeriod d (2,1) l) :
    p=f ∨ p=l ∨ (f=2*p ∧ p%2=1) := by
  obtain ⟨q,hq,_,hits⟩ := bounded_exact_period d hd (referenceSeed a b)
  have ref : ExactPeriod d (referenceSeed a b) q := ⟨hq,hits⟩
  rcases primitive_period_dichotomy hd cop per ref with rfl|⟨dbl,odd⟩
  · unfold referenceSeed at ref
    split at ref
    · exact Or.inr (Or.inl (exact_period_unique ref luc))
    · exact Or.inl (exact_period_unique ref fib)
  · have fq := (reference_period_off_four hd (by omega : ¬4 ∣ q) a b).mp ref
    exact Or.inr (Or.inr ⟨(exact_period_unique fib fq).trans dbl,odd⟩)

theorem primitive_odd_period_test {d a b r : ℕ} (hd : 0<d) (cop : a.gcd b=1) (odd : r%2=1) :
    ExactPeriod d (a,b) r ↔ Returns d (a,b) r ∧
      (ExactPeriod d (0,1) r ∨ ExactPeriod d (0,1) (2*r)) := by
  have one := reference_period_off_four hd (by omega : ¬4 ∣ r) a b
  have two := reference_period_off_four hd (by omega : ¬4 ∣ 2*r) a b
  constructor
  · intro per
    refine ⟨(per.2 _).mpr (dvd_refl _),?_⟩
    obtain ⟨q,hq,_,hits⟩ := bounded_exact_period d hd (referenceSeed a b)
    have ref : ExactPeriod d (referenceSeed a b) q := ⟨hq,hits⟩
    rcases primitive_period_dichotomy hd cop per ref with rfl|⟨rfl,_⟩
    · exact Or.inl (one.mp ref)
    · exact Or.inr (two.mp ref)
  · rintro ⟨hit,fib|fib⟩
    · have h := primitive_midpoint_period hd cop (one.mpr fib)
      simpa [midpointPeriod,show r%4≠2 by omega] using h
    · have h := primitive_midpoint_period hd cop (two.mpr fib)
      simpa [midpointPeriod,show 2*r%4=2 by omega,hit] using h

theorem midpoint_eleven_family {s : ℕ} (pos : 0<s) :
    ExactPeriod (11*s) (s,4*s) 5 ∧ ExactPeriod (11*s) (s,8*s) 10 := by
  have hd : 0<11*s := by omega
  have reduce (b q : ℕ) : ExactPeriod (11*s) (s,b*s) q ↔ ExactPeriod 11 (1,b) q := by
    simpa [scalePair,Nat.gcd_eq_right (dvd_mul_left s 11),Nat.mul_div_cancel _ pos,Nat.mul_comm s b]
      using exact_period_scaled_seed hd s (1,b) q
  exact ⟨(reduce 4 5).mpr mod_eleven_seed_periods.1,(reduce 8 10).mpr mod_eleven_seed_periods.2.1⟩

/-- Largest modulus at which some coprime pair returns at a positive odd index. -/
def oddPrimitiveFactor (n : ℕ) := (orbit next (2,1) n).1 / returnGcd n

theorem seed_return_displacements (d n a b : ℕ) :
    Returns d (a,b) n ↔ d ∣ a*Nat.fib n+b*(Nat.fib (n+1)-1) ∧
      d ∣ b*Nat.fib n+(a+b)*(Nat.fib (n+1)-1) := by
  let f := Nat.fib n
  let c := Nat.fib (n+1)-1
  have succ : Nat.fib (n+1)=c+1 := by
    dsimp [c]; have := Nat.fib_pos.mpr (by omega : 0<n+1); omega
  have move : seedAction (a,b) (0,1)=next (a,b) := by simp [seedAction,next]
  have state : orbit next (next (a,b)) n =
      seedSum (next (a,b)) (scalePair 1 (seedAction (a,b) (f,c))) := by
    rw [← move,seed_superposition,fib_pair,succ]
    apply Prod.ext <;> simp [seedSum,scalePair,seedAction,f] <;> ring
  exact (return_advance_iff d (a,b) n).symm.trans
    ((seed_shift_return d n 1 _ _ state).trans (by simp [seedContent,seedAction,f,c,Nat.dvd_gcd_iff]))

theorem odd_displacement_determinant (k : ℕ) :
    let n := 2*k+1
    let f := Nat.fib n
    let c := Nat.fib (n+1)-1
    f*(f+c)=c*c+(orbit next (2,1) n).1 := by
  dsimp only
  let n:=2*k+1
  let f:=Nat.fib n
  let b:=Nat.fib (n+1)
  let c:=b-1
  have cass := (cassini_even_odd k).2
  change f*Nat.fib (n+2)=b^2+1 at cass
  rw [@Nat.fib_add_two n] at cass
  change f*(f+b)=b^2+1 at cass
  have pos : 0<b := Nat.fib_pos.mpr (by dsimp [n]; omega)
  have fb : f≤b := Nat.fib_mono (by omega : n≤n+1)
  have gap : c+1=b := by dsimp [c]; omega
  have trace : (2*b-f)+f=2*b := by omega
  rw [lucas_half_trace]
  change f*(f+c)=c*c+(2*b-f)
  rw [← gap] at cass trace ⊢
  nlinarith only [cass,trace]

private theorem primitive_matrix_upper {a b g u v h d : ℕ} (cop : a.gcd b=1)
    (det : u*(u+v)=v*v+h)
    (l : d ∣ g*(u*a+v*b)) (r : d ∣ g*(v*a+(u+v)*b)) : d ∣ g*h := by
  have ca : (u+v)*(g*(u*a+v*b))=v*(g*(v*a+(u+v)*b))+g*h*a := by
    linear_combination (g*a)*det
  have cb : u*(g*(v*a+(u+v)*b))=v*(g*(u*a+v*b))+g*h*b := by
    linear_combination (g*b)*det
  have da := dvd_mul_of_dvd_right l (u+v)
  have db := dvd_mul_of_dvd_right r u
  rw [ca] at da
  rw [cb] at db
  have both := Nat.dvd_gcd ((Nat.dvd_add_right (dvd_mul_of_dvd_right r v)).mp da)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right l v)).mp db)
  simpa [Nat.gcd_mul_left,cop] using both

private theorem primitive_matrix_witness {g u v h : ℕ} (gp : 0<g) (hp : 0<h)
    (cop : u.gcd v=1) (det : u*(u+v)=v*v+h) :
    ∃ a b : ℕ, a.gcd b=1 ∧ g*h ∣ g*(u*a+v*b) ∧ g*h ∣ g*(v*a+(u+v)*b) := by
  let a:=u+v
  let b:=g*h*a-v
  have pos := Nat.mul_pos gp hp
  have le : v≤g*h*a := (show v≤a by dsimp [a]; omega).trans (Nat.le_mul_of_pos_left a pos)
  have sum : b+v=g*h*a := Nat.sub_add_cancel le
  have unit : a.gcd v=1 := by simpa [a] using cop
  have ab : a.gcd b=1 := by
    have dv : a.gcd b ∣ v := (Nat.dvd_add_left (Nat.gcd_dvd_right a b)).mp (by
      rw [Nat.add_comm,sum]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) _)
    have one := Nat.dvd_gcd (Nat.gcd_dvd_left a b) dv
    rw [unit] at one
    exact Nat.dvd_one.mp one
  refine ⟨a,b,ab,⟨1+v*g*a,?_⟩,⟨g*a*a,?_⟩⟩
  · change u*a=v*v+h at det
    linear_combination g*det + (g*v)*sum
  · change g*(v*a+a*b)=_
    linear_combination (g*a)*sum

private theorem odd_matrix_data (k : ℕ) :
    let n:=2*k+1
    let g:=returnGcd n
    ∃ u v h : ℕ, 0<g ∧ 0<h ∧ u.gcd v=1 ∧ Nat.fib n=g*u ∧ Nat.fib (n+1)-1=g*v ∧
      u*(u+v)=v*v+h ∧ (orbit next (2,1) n).1=g*(g*h) ∧ oddPrimitiveFactor n=g*h := by
  let n:=2*k+1
  let f:=Nat.fib n
  let c:=Nat.fib (n+1)-1
  let g:=returnGcd n
  let u:=f/g
  let v:=c/g
  let l:=(orbit next (2,1) n).1
  have fn : 0<f := Nat.fib_pos.mpr (by dsimp [n]; omega)
  have gp : 0<g := return_gcd_positive (by dsimp [n]; omega)
  have fu : f=g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left f c)).symm
  have cv : c=g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right f c)).symm
  have unit : u.gcd v=1 := Nat.gcd_div_gcd_div_gcd_of_pos_left fn
  have pos : 0<l := by
    dsimp [l]; rw [lucas_half_trace]
    have := Nat.fib_mono (by omega : n≤n+1)
    omega
  have det : f*(f+c)=c*c+l := odd_displacement_determinant k
  rw [fu,cv] at det
  have balance : (g*g)*(u*(u+v))=(g*g)*(v*v)+l := by linear_combination det
  have lt : v*v<u*(u+v) := by
    by_contra! le
    have bad := Nat.mul_le_mul_left (g*g) le
    omega
  obtain ⟨h,eq⟩ := Nat.exists_eq_add_of_le lt.le
  have lh : l=g*(g*h) := by rw [eq,Nat.mul_add] at balance; nlinarith only [balance]
  refine ⟨u,v,h,gp,by omega,unit,fu,cv,eq,lh,?_⟩
  change l/g=g*h
  rw [lh,Nat.mul_div_cancel_left _ gp]

theorem odd_primitive_return_moduli (d k : ℕ) :
    (∃ a b : ℕ, a.gcd b=1 ∧ Returns d (a,b) (2*k+1)) ↔ d ∣ oddPrimitiveFactor (2*k+1) := by
  let n:=2*k+1
  let g:=returnGcd n
  obtain ⟨u,v,h,gp,hp,unit,fu,cv,det,_,val⟩ := odd_matrix_data k
  change oddPrimitiveFactor n=g*h at val
  have test (a b : ℕ) : Returns d (a,b) n ↔ d ∣ g*(u*a+v*b) ∧ d ∣ g*(v*a+(u+v)*b) := by
    rw [seed_return_displacements,fu,cv]
    change (d ∣ a*(g*u)+b*(g*v) ∧ d ∣ b*(g*u)+(a+b)*(g*v)) ↔ _
    ring_nf
  rw [val]
  constructor
  · rintro ⟨a,b,cop,ret⟩
    obtain ⟨left,right⟩ := (test a b).mp ret
    exact primitive_matrix_upper cop det left right
  · intro div
    obtain ⟨a,b,cop,left,right⟩ := primitive_matrix_witness gp hp unit det
    exact ⟨a,b,cop,(test a b).mpr ⟨dvd_trans div left,dvd_trans div right⟩⟩

theorem odd_primitive_factor_product (k : ℕ) :
    returnGcd (2*k+1) * oddPrimitiveFactor (2*k+1) = (orbit next (2,1) (2*k+1)).1 := by
  obtain ⟨u,v,h,_,_,_,_,_,_,eq,val⟩ := odd_matrix_data k
  rw [val,eq]

theorem odd_primitive_factor_closed (k : ℕ) : oddPrimitiveFactor (2*k+1) =
    if 3 ∣ 2*k+1 then (orbit next (2,1) (2*k+1)).1/2 else (orbit next (2,1) (2*k+1)).1 := by
  unfold oddPrimitiveFactor
  rw [odd_return_gcd]
  split <;> simp

theorem odd_primitive_exact_moduli {d k : ℕ} (hd : 0<d) :
    (∃ a b : ℕ, a.gcd b=1 ∧ ExactPeriod d (a,b) (2*k+1)) ↔
    d ∣ oddPrimitiveFactor (2*k+1) ∧
      (ExactPeriod d (0,1) (2*k+1) ∨ ExactPeriod d (0,1) (2*(2*k+1))) := by
  rw [← odd_primitive_return_moduli]
  constructor
  · rintro ⟨a,b,cop,p⟩
    have h := (primitive_odd_period_test hd cop (by omega : (2*k+1)%2=1)).mp p
    exact ⟨⟨a,b,cop,h.1⟩,h.2⟩
  · rintro ⟨⟨a,b,cop,hit⟩,p⟩
    exact ⟨a,b,cop,(primitive_odd_period_test hd cop (by omega)).mpr ⟨hit,p⟩⟩

private theorem odd_lucas_growth (k : ℕ) :
    2*(orbit next (2,1) (2*k+1)).1 < (orbit next (2,1) (2*(k+1)+1)).1 := by
  have grow (n : ℕ) : 0<(orbit next (2,1) (n+1)).1 ∧
      (orbit next (2,1) (n+1)).1 < (orbit next (2,1) (n+1)).2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      change 0 < (orbit next (2,1) (n+1)).2 ∧ (orbit next (2,1) (n+1)).2 <
        (orbit next (2,1) (n+1)).1 + (orbit next (2,1) (n+1)).2
      omega
  have h := grow (2*k)
  rw [show 2*(k+1)+1=(2*k+1)+2 by omega]
  change 2*_ < (orbit next (2,1) (2*k+1)).1 + (orbit next (2,1) (2*k+1)).2
  omega

theorem odd_primitive_factor_increasing :
    StrictMono (fun k => oddPrimitiveFactor (2*k+1)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have lower := odd_primitive_factor_product k
  have upper := odd_primitive_factor_product (k+1)
  rw [odd_return_gcd] at lower upper
  have h := odd_lucas_growth k
  split at lower <;> split at upper <;> omega

theorem odd_maximum_exact_period (k : ℕ) :
    let d:=oddPrimitiveFactor (2*k+1)
    0<d ∧ ∃ a b : ℕ, a.gcd b=1 ∧ ExactPeriod d (a,b) (2*k+1) := by
  let d:=oddPrimitiveFactor (2*k+1)
  obtain ⟨u,v,h,gp,hp,_,_,_,_,_,val⟩ := odd_matrix_data k
  have pos : 0<d := by dsimp [d]; rw [val]; exact Nat.mul_pos gp hp
  obtain ⟨a,b,cop,hit⟩ := (odd_primitive_return_moduli d k).mpr (dvd_refl _)
  obtain ⟨p,pp,_,test⟩ := bounded_exact_period d pos (a,b)
  have per : ExactPeriod d (a,b) p := ⟨pp,test⟩
  have div := (per.2 _).mp hit
  have small := Nat.le_of_dvd (by omega : 0<2*k+1) div
  have odd : p%2=1 := by
    by_contra! notodd
    have two : 2 ∣ p := by omega
    have := dvd_trans two div
    omega
  have idx : p=2*(p/2)+1 := by omega
  have self := (per.2 p).mpr (dvd_refl _)
  rw [idx] at self
  have fac := (odd_primitive_return_moduli d (p/2)).mp ⟨a,b,cop,self⟩
  have pos' : 0<oddPrimitiveFactor (2*(p/2)+1) := by
    obtain ⟨_,_,_,g,h,_,_,_,_,_,eq⟩ := odd_matrix_data (p/2)
    rw [eq]; exact Nat.mul_pos g h
  have bound := Nat.le_of_dvd pos' fac
  have eq : p=2*k+1 := by
    by_contra! neq
    have bad := odd_primitive_factor_increasing (show p/2<k by omega)
    change oddPrimitiveFactor (2*(p/2)+1)<d at bad
    omega
  exact ⟨pos,a,b,cop,(congrArg (ExactPeriod d (a,b)) eq).mp per⟩

theorem no_seed_period_two (d a b : ℕ) : ¬ExactPeriod d (a,b) 2 := by
  intro per
  have hit := (per.2 2).mpr (dvd_refl _)
  have div := (seed_return_four_plus_two d 0 (a,b)).mp hit
  change d ∣ 1 * a.gcd b at div
  rw [Nat.one_mul,Nat.dvd_gcd_iff] at div
  have := exact_period_unique per ((seed_period_one_iff d a b).mpr div)
  omega

theorem primitive_period_spectrum (p : ℕ) :
    (∃ d a b : ℕ, 0<d ∧ a.gcd b=1 ∧ ExactPeriod d (a,b) p) ↔ p=1 ∨ 3≤p := by
  constructor
  · rintro ⟨d,a,b,_,_,per⟩
    have pos := per.1
    have ne : p≠2 := fun eq => no_seed_period_two d a b (eq ▸ per)
    omega
  · intro allowed
    by_cases even : 2 ∣ p
    · obtain ⟨d,hd,per⟩ := (lucas_period_spectrum (p:=p)).mpr (Or.inr (Or.inr ⟨by omega,even⟩))
      exact ⟨d,2,1,hd,by decide,per⟩
    · obtain ⟨hd,a,b,cop,per⟩ := odd_maximum_exact_period (p/2)
      rw [show 2*(p/2)+1=p by omega] at hd per
      exact ⟨_,a,b,hd,cop,per⟩

theorem all_seed_period_spectrum (p : ℕ) :
    (∃ d a b : ℕ, 0<d ∧ ExactPeriod d (a,b) p) ↔ p=1 ∨ 3≤p := by
  constructor
  · rintro ⟨d,a,b,_,per⟩
    have pos := per.1
    have ne : p≠2 := fun eq => no_seed_period_two d a b (eq ▸ per)
    omega
  · intro h
    obtain ⟨d,a,b,hd,_,per⟩ := (primitive_period_spectrum p).mpr h
    exact ⟨d,a,b,hd,per⟩

theorem primitive_period_nine_moduli {d : ℕ} (hd : 0<d) :
    (∃ a b : ℕ, a.gcd b=1 ∧ ExactPeriod d (a,b) 9) ↔ d=19 ∨ d=38 := by
  have factor : oddPrimitiveFactor 9=38 := by decide
  have one : ExactPeriod 1 (0,1) 1 := (seed_period_one_iff ..).mpr (by decide)
  have nineteen : ExactPeriod 19 (0,1) 18 := (exact_period_certificate ..).mpr (by decide)
  have thirtyEight : ExactPeriod 38 (0,1) 18 := by
    simpa only [show Nat.lcm 2 19=38 by decide,show Nat.lcm 3 18=18 by decide] using exact_period_lcm pisano_two nineteen
  rw [odd_primitive_exact_moduli (k:=4) hd,factor]
  constructor
  · rintro ⟨div,old⟩
    have bound := Nat.le_of_dvd (by decide : 0<38) div
    have table : ∀ t : Fin 39, t.val ∣ 38 → t.val=1 ∨ t.val=2 ∨ t.val=19 ∨ t.val=38 := by decide
    rcases table ⟨d,by omega⟩ div with e|e|e
    · change d=1 at e; subst d
      rcases old with h|h <;> have := exact_period_unique one h <;> omega
    · change d=2 at e; subst d
      rcases old with h|h <;> have := exact_period_unique pisano_two h <;> omega
    · exact e
  · rintro (rfl|rfl)
    · exact ⟨by decide,Or.inr nineteen⟩
    · exact ⟨dvd_refl _,Or.inr thirtyEight⟩

theorem period_nine_witnesses : ExactPeriod 19 (1,5) 9 ∧ ExactPeriod 38 (1,24) 9 :=
  ⟨(exact_period_certificate ..).mpr (by decide),(exact_period_certificate ..).mpr (by decide)⟩

/-- Sum over one representative of every residue, using 1 through d. -/
def residueSum (d : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range d, f (i+1)

def gridSum (d : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  residueSum d fun b => residueSum d fun a => f a b

def returnPopulation (d n : ℕ) : ℕ :=
  gridSum d fun a b => if Returns d (a,b) n then 1 else 0

private theorem quotient_telescope (n q t : ℕ) :
    residueSum n (fun a => if q ∣ t+a then 1 else 0) + t/q = (t+n)/q := by
  induction n with
  | zero => simp [residueSum]
  | succ n ih =>
    simp only [residueSum, Finset.sum_range_succ] at ih ⊢
    rw [← Nat.add_assoc t n 1, Nat.succ_div]
    omega

theorem shifted_multiple_count {d : ℕ} (hd : 0<d) (s t : ℕ) :
    residueSum d (fun a => if d ∣ s*(t+a) then 1 else 0) = d.gcd s := by
  let g := d.gcd s
  let q := d/g
  have cancel (z : ℕ) : d ∣ s*z ↔ q ∣ z := by
    simpa only [Nat.mul_zero,Nat.modEq_zero_iff_dvd] using
      (scaled_congruence (d:=d) (s:=s) (a:=z) (b:=0) hd)
  have prod : q*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d s)
  have qp : 0<q := Nat.pos_of_ne_zero (fun eq => by rw [eq,Nat.zero_mul] at prod; omega)
  have divides : q ∣ d := ⟨g,prod.symm⟩
  have quo : d/q=g := by calc
    d/q = (q*g)/q := congrArg (· / q) prod.symm
    _ = g := Nat.mul_div_cancel_left g qp
  simp only [cancel]
  have sum := quotient_telescope d q t
  rw [Nat.add_div_of_dvd_left divides,quo] at sum
  omega

theorem shifted_grid_population {d : ℕ} (hd : 0<d) (s u : ℕ) (shift : ℕ → ℕ) :
    gridSum d (fun a b => if d ∣ s*(shift b+a) ∧ d ∣ u*b then 1 else 0) =
      d.gcd s * d.gcd u := by
  have row (b : ℕ) : residueSum d (fun a => if d ∣ s*(shift b+a) ∧ d ∣ u*b then 1 else 0) =
      d.gcd s * (if d ∣ u*b then 1 else 0) := by
    by_cases h : d ∣ u*b
    · simpa [h] using shifted_multiple_count hd s (shift b)
    · simp [h,residueSum]
  simp only [gridSum,row]
  unfold residueSum
  rw [← Finset.mul_sum]
  congr 1
  simpa [residueSum] using shifted_multiple_count hd u 0

theorem return_population_four_plus_two {d : ℕ} (hd : 0<d) (k : ℕ) :
    returnPopulation d (2*(2*k+1)) = (d.gcd (orbit next (2,1) (2*k+1)).1)^2 := by
  simpa only [returnPopulation,seed_return_four_plus_two,seedContent,← Nat.gcd_mul_left,
    Nat.dvd_gcd_iff,Nat.zero_add,pow_two] using
    shifted_grid_population hd (orbit next (2,1) (2*k+1)).1 (orbit next (2,1) (2*k+1)).1 (fun _ => 0)

theorem return_population_four_mul {d : ℕ} (hd : 0<d) (k : ℕ) :
    returnPopulation d (2*(2*k)) = d.gcd (Nat.fib (2*k)) * d.gcd (5*Nat.fib (2*k)) := by
  let s := Nat.fib (2*k)
  have test (a b : ℕ) : Returns d (a,b) (2*(2*k)) ↔ d ∣ s*(3*b+a) ∧ d ∣ (5*s)*b := by
    rw [seed_return_four_mul]
    change d ∣ s*((a+3*b).gcd (5*b)) ↔ _
    rw [← Nat.gcd_mul_left,Nat.dvd_gcd_iff, Nat.add_comm a (3*b)]
    rw [show s*(5*b)=(5*s)*b by ring]
  simpa only [returnPopulation,test] using
    shifted_grid_population hd s (5*s) (fun b => 3*b)

theorem return_population_twenty_four {d : ℕ} (hd : 0<d) :
    returnPopulation d 24 = d.gcd 144 * d.gcd 720 := by
  exact return_population_four_mul hd 6

/-- Test the bounded certificate for a first return. -/
def exactReturnBit (d n : ℕ) (x : Pair) : ℕ :=
  if 0<n ∧ Returns d x n ∧ (Finset.Ico 1 n).filter (Returns d x) = ∅ then 1 else 0

def exactPopulation (d n : ℕ) : ℕ := gridSum d fun a b => exactReturnBit d n (a,b)

private theorem grid_add (d : ℕ) (f h : ℕ → ℕ → ℕ) :
    gridSum d f + gridSum d h = gridSum d (fun a b => f a b + h a b) := by
  simp [gridSum,residueSum,Finset.sum_add_distrib]

theorem exact_population_twenty_four_balance {d : ℕ} (hd : 0<d) :
    exactPopulation d 24 + returnPopulation d 12 + returnPopulation d 8 =
      returnPopulation d 24 + returnPopulation d 4 := by
  unfold exactPopulation returnPopulation
  simp only [grid_add]
  apply congrArg (gridSum d)
  funext a b
  let x : Pair := (a,b)
  have inter : Returns d x 4 ↔ Returns d x 12 ∧ Returns d x 8 := seed_return_gcd hd x 12 8
  have lift12 (h : Returns d x 12) : Returns d x 24 := return_multiple _ _ 12 2 h
  have lift8 (h : Returns d x 8) : Returns d x 24 := return_multiple _ _ 8 3 h
  change exactReturnBit d 24 x + (if Returns d x 12 then 1 else 0) +
    (if Returns d x 8 then 1 else 0) = (if Returns d x 24 then 1 else 0) + (if Returns d x 4 then 1 else 0)
  simp only [exactReturnBit,Finset.filter_eq_empty_iff,← exact_period_certificate,period_24_seed_test hd,inter]
  by_cases a12 : Returns d x 12 <;> by_cases a8 : Returns d x 8 <;> by_cases a24 : Returns d x 24 <;>
    simp_all

theorem exact_population_twenty_four {d : ℕ} (hd : 0<d) :
    exactPopulation d 24 = d.gcd 144 * d.gcd 720 + d.gcd 5 -
      (d.gcd 8 * d.gcd 40 + d.gcd 3 * d.gcd 15) := by
  have four : returnPopulation d 4 = d.gcd 1 * d.gcd 5 := return_population_four_mul hd 1
  have eight : returnPopulation d 8 = d.gcd 3 * d.gcd 15 := return_population_four_mul hd 2
  have twelve : returnPopulation d 12 = d.gcd 8 * d.gcd 40 := return_population_four_mul hd 3
  have eq := exact_population_twenty_four_balance hd
  rw [four,eight,twelve,return_population_twenty_four hd,Nat.gcd_one_right,one_mul] at eq
  omega

theorem population_mod_twenty_four :
    returnPopulation 24 24=576 ∧ exactPopulation 24 24=504 := by
  rw [return_population_twenty_four (by decide),exact_population_twenty_four (by decide)]
  decide

/-- The gcd of the two displacements after advancing the seed once. -/
def seedReturnFactor (a b n : ℕ) : ℕ :=
  let f := Nat.fib n
  let c := Nat.fib (n+1)-1
  (a*f+b*c).gcd (b*f+(a+b)*c)

theorem seed_return_factor_test (d a b n : ℕ) :
    Returns d (a,b) n ↔ d ∣ seedReturnFactor a b n := by
  rw [seed_return_displacements,seedReturnFactor,Nat.dvd_gcd_iff]

theorem seed_return_factor_positive {a b n : ℕ} (nz : a≠0 ∨ b≠0) (hn : 0<n) :
    0<seedReturnFactor a b n := by
  have f : 0<Nat.fib n := Nat.fib_pos.mpr hn
  unfold seedReturnFactor
  rcases nz with ha | hb
  · apply Nat.gcd_pos_of_pos_left
    positivity
  · apply Nat.gcd_pos_of_pos_right
    positivity

theorem seed_prime_preimage {d n : ℕ} (hd : 0<d) (hn : 0<n) (a b : ℕ) :
    ExactPeriod d (a,b) n ↔ d ∣ seedReturnFactor a b n ∧
      ∀ k t, t.Prime → n=k*t → ¬ d ∣ seedReturnFactor a b k := by
  simp only [prime_index_period_test hd hn,seed_return_factor_test]

theorem seed_maximum_preimage {d a b n : ℕ} (nz : a≠0 ∨ b≠0)
    (per : ExactPeriod d (a,b) n) :
    d ∣ seedReturnFactor a b n ∧ d ≤ seedReturnFactor a b n ∧
    ExactPeriod (seedReturnFactor a b n) (a,b) n := by
  have div := (seed_return_factor_test d a b n).mp ((per.2 n).mpr (dvd_refl _))
  exact ⟨div,Nat.le_of_dvd (seed_return_factor_positive nz per.1) div,
    (period_retained_iff _ div per).mpr ((seed_return_factor_test ..).mpr (dvd_refl _))⟩

theorem seed_preimage_exists {a b n : ℕ} (nz : a≠0 ∨ b≠0) (hn : 0<n) :
    (∃ d, 0<d ∧ ExactPeriod d (a,b) n) ↔
    ∀ k t, t.Prime → n=k*t → ¬seedReturnFactor a b n ∣ seedReturnFactor a b k := by
  have pos := seed_return_factor_positive nz hn
  constructor
  · rintro ⟨d,_,per⟩
    exact ((seed_prime_preimage pos hn a b).mp (seed_maximum_preimage nz per).2.2).2
  · exact fun h => ⟨_,pos,(seed_prime_preimage pos hn a b).mpr ⟨dvd_refl _,h⟩⟩

/-- Enumerate positive moduli, excluding divisors of every supplied earlier factor. -/
def seedModuliWithCuts (a b n : ℕ) (cuts : List ℕ) : List ℕ :=
  (List.range' 1 (seedReturnFactor a b n)).filter fun d =>
    decide (d ∣ seedReturnFactor a b n) && cuts.all (fun k => decide (¬d ∣ seedReturnFactor a b k))

theorem seed_preimage_sieve {a b n d : ℕ} (nz : a≠0 ∨ b≠0) (hn : 0<n) (cuts : List ℕ)
    (earlier : ∀ k ∈ cuts, 0<k ∧ k<n)
    (cover : ∀ k t, t.Prime → n=k*t → k ∈ cuts) :
    d ∈ seedModuliWithCuts a b n cuts ↔ 0<d ∧ ExactPeriod d (a,b) n := by
  simp only [seedModuliWithCuts,List.mem_filter,List.mem_range'_1,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨lo,_⟩,hit,miss⟩
    exact ⟨lo,(seed_prime_preimage lo hn a b).mpr ⟨hit,fun k t ht eq => miss k (cover k t ht eq)⟩⟩
  · rintro ⟨hd,per⟩
    obtain ⟨hit,le,_⟩ := seed_maximum_preimage nz per
    refine ⟨⟨hd,by omega⟩,hit,?_⟩
    intro k hk div
    have dp := (per.2 k).mp ((seed_return_factor_test ..).mpr div)
    have h := earlier k hk
    exact (Nat.not_le_of_lt h.2) (Nat.le_of_dvd h.1 dp)

def seedPeriodModuli (a b n : ℕ) : List ℕ :=
  seedModuliWithCuts a b n ((List.range' 1 (n-1)).filter (fun k => decide (k ∣ n)))

theorem seed_period_moduli_complete {a b n d : ℕ} (nz : a≠0 ∨ b≠0) (hn : 0<n) :
    d ∈ seedPeriodModuli a b n ↔ 0<d ∧ ExactPeriod d (a,b) n := by
  apply seed_preimage_sieve nz hn
  · simp only [List.mem_filter,List.mem_range'_1]
    omega
  · intro k t ht eq
    have kp : 0<k := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.zero_mul] at eq; omega)
    have lt : k<n := by simpa only [eq,Nat.mul_one] using Nat.mul_lt_mul_of_pos_left ht.one_lt kp
    simp only [List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
    exact ⟨⟨kp,by omega⟩,⟨t,eq⟩⟩

theorem seed_period_fifteen_examples :
    seedPeriodModuli 1 4 15=[22] ∧ seedPeriodModuli 1 5 15=[] := by decide

theorem zero_seed_preimage (d n : ℕ) : ExactPeriod d (0,0) n ↔ n=1 := by
  have one : ExactPeriod d (0,0) 1 := (seed_period_one_iff ..).mpr ⟨dvd_zero _,dvd_zero _⟩
  exact ⟨fun per => exact_period_unique per one, fun eq => eq ▸ one⟩

/-- Divisors of the return factor split according to their unique exact period. -/
theorem seed_return_moduli_partition {a b n : ℕ} (nz : a≠0 ∨ b≠0) (hn : 0<n) :
    n.divisors.biUnion (fun k => (seedPeriodModuli a b k).toFinset) =
      (seedReturnFactor a b n).divisors := by
  ext d
  simp only [Finset.mem_biUnion,List.mem_toFinset,Nat.mem_divisors]
  constructor
  · rintro ⟨k,⟨div,_⟩,hk⟩
    have kp : 0<k := Nat.pos_of_dvd_of_pos div hn
    have per := ((seed_period_moduli_complete nz kp).mp hk).2
    exact ⟨(seed_return_factor_test ..).mp ((per.2 n).mpr div),
      (seed_return_factor_positive nz hn).ne'⟩
  · rintro ⟨div,_⟩
    have hd := Nat.pos_of_dvd_of_pos div (seed_return_factor_positive nz hn)
    obtain ⟨k,kp,_,hit⟩ := bounded_exact_period d hd (a,b)
    have per : ExactPeriod d (a,b) k := ⟨kp,hit⟩
    exact ⟨k,⟨(per.2 n).mp ((seed_return_factor_test ..).mpr div),hn.ne'⟩,
      (seed_period_moduli_complete nz kp).mpr ⟨hd,per⟩⟩

theorem seed_modulus_count_sum {a b n : ℕ} (nz : a≠0 ∨ b≠0) (hn : 0<n) :
    ∑ k ∈ n.divisors, (seedPeriodModuli a b k).length = (seedReturnFactor a b n).divisors.card := by
  rw [← seed_return_moduli_partition nz hn, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    have nodup : (seedPeriodModuli a b k).Nodup := List.Nodup.filter _ (List.nodup_range' _ (by decide : 0<1))
    simp [List.card_toFinset,nodup.dedup]
  · intro i hi j hj ne
    refine Finset.disjoint_left.mpr fun d hdi hdj => ne ?_
    apply exact_period_unique (d:=d) (x:=(a,b))
    · exact ((seed_period_moduli_complete nz (Nat.pos_of_mem_divisors hi)).mp (List.mem_toFinset.mp hdi)).2
    · exact ((seed_period_moduli_complete nz (Nat.pos_of_mem_divisors hj)).mp (List.mem_toFinset.mp hdj)).2

/-- Count exact moduli using the Möbius function and return-factor divisor counts. -/
theorem seed_modulus_count_moebius {a b n : ℕ} (nz : a≠0 ∨ b≠0) (hn : 0<n) :
    (∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius p.1 *
      ((seedReturnFactor a b p.2).divisors.card : ℤ)) = (seedPeriodModuli a b n).length := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R:=ℤ)
    (f:=fun k => ((seedPeriodModuli a b k).length : ℤ))
    (g:=fun k => ((seedReturnFactor a b k).divisors.card : ℤ))).mp _ n hn
  intro k hk
  exact_mod_cast seed_modulus_count_sum nz hk

theorem seed_modulus_count_24_formula {a b : ℕ} (nz : a≠0 ∨ b≠0) :
    (seedPeriodModuli a b 24).length + (seedReturnFactor a b 12).divisors.card +
      (seedReturnFactor a b 8).divisors.card =
    (seedReturnFactor a b 24).divisors.card + (seedReturnFactor a b 4).divisors.card := by
  have s4 := seed_modulus_count_sum (n:=4) nz (by decide)
  have s8 := seed_modulus_count_sum (n:=8) nz (by decide)
  have s12 := seed_modulus_count_sum (n:=12) nz (by decide)
  have s24 := seed_modulus_count_sum (n:=24) nz (by decide)
  rw [show (4:ℕ).divisors={1,2,4} by decide] at s4
  rw [show (8:ℕ).divisors={1,2,4,8} by decide] at s8
  rw [show (12:ℕ).divisors={1,2,3,4,6,12} by decide] at s12
  rw [show (24:ℕ).divisors={1,2,3,4,6,8,12,24} by decide] at s24
  norm_num [Finset.sum_insert] at s4 s8 s12 s24
  omega

set_option maxRecDepth 8000 in
theorem seed_modulus_count_twenty_four :
    (seedPeriodModuli 0 1 24).length=10 ∧ (seedPeriodModuli 2 1 24).length=20 := by
  have f := seed_modulus_count_24_formula (a:=0) (b:=1) (by decide)
  have l := seed_modulus_count_24_formula (a:=2) (b:=1) (by decide)
  have fs : ((seedReturnFactor 0 1 24).divisors.card,(seedReturnFactor 0 1 12).divisors.card,
      (seedReturnFactor 0 1 8).divisors.card,(seedReturnFactor 0 1 4).divisors.card)=(15,4,2,1) := by decide
  have ls : ((seedReturnFactor 2 1 24).divisors.card,(seedReturnFactor 2 1 12).divisors.card,
      (seedReturnFactor 2 1 8).divisors.card,(seedReturnFactor 2 1 4).divisors.card)=(30,8,4,2) := by decide
  simp only [Prod.mk.injEq] at fs ls
  omega

/-- At an old return for an odd base greater than two, one Fibonacci
coordinate detects return at every power of the base. -/
theorem odd_power_return_test {d n : ℕ} (hd : 2 < d) (odd : d.Coprime 2)
    (hit : Returns d (0,1) n) (j : ℕ) :
    Returns (d^j) (0,1) n ↔ d^j ∣ Nat.fib n := by
  let c := Nat.fib (n+1)-1
  have pos := Nat.fib_pos.mpr (show 0 < n+1 by omega)
  have next : Nat.fib (n+1) = c+1 := by dsimp [c]; omega
  have old := Nat.dvd_gcd_iff.mp ((return_gcd_test d n).mp hit)
  have dc : d ∣ c := old.2
  have product : c*(c+2) = Nat.fib n * Nat.fib (n+2) := by
    rcases cassini_unit n with h | h
    · rw [next] at h; nlinarith
    · rw [next] at h
      have bad : c*(c+2)+2 = Nat.fib n * Nat.fib (n+2) := by nlinarith
      have div : d ∣ c*(c+2)+2 := bad ▸ dvd_mul_of_dvd_left old.1 _
      have small := (Nat.dvd_add_right (dvd_mul_of_dvd_left dc (c+2))).mp div
      have := Nat.le_of_dvd (by decide : 0<2) small
      omega
  rw [return_gcd_test, returnGcd, Nat.dvd_gcd_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have cop : d.Coprime (c+2) := (Nat.coprime_add_iff_right dc).mpr odd
  have div : d^j ∣ c*(c+2) := product ▸ dvd_mul_of_dvd_left h _
  exact (cop.pow_left j).dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using div)

theorem odd_power_period_retained {d q : ℕ} (hd : 2 < d) (odd : d.Coprime 2)
    (old : ExactPeriod d (0,1) q) (j : ℕ) :
    ExactPeriod (d^(j+1)) (0,1) q ↔ d^(j+1) ∣ Nat.fib q := by
  rw [period_retained_iff (0,1) (show d ∣ d^(j+1) by simp [pow_succ]) old]
  exact odd_power_return_test hd odd ((old.2 q).mpr (dvd_refl q)) _

theorem wall_sun_sun_square_test {p q : ℕ} (hp : 2 < p) (prime : Nat.Prime p)
    (old : ExactPeriod p (0,1) q) :
    ExactPeriod (p^2) (0,1) q ↔ p^2 ∣ Nat.fib q := by
  have odd : p.Coprime 2 := prime.coprime_iff_not_dvd.mpr (by
    intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  exact odd_power_period_retained hp odd old 1

/-- Exactly the odd multiples of the shorter period distinguish the two seeds. -/
theorem reference_return_difference {d a b p q : ℕ} (hd : 0<d) (cop : a.gcd b=1)
    (per : ExactPeriod d (a,b) p) (ref : ExactPeriod d (referenceSeed a b) q) (n : ℕ) :
    (Returns d (a,b) n ∧ ¬Returns d (referenceSeed a b) n) ↔
      p≠q ∧ n%2=1 ∧ p ∣ n := by
  constructor
  · rintro ⟨hit,miss⟩
    have div := (per.2 n).mp hit
    refine ⟨fun eq => miss ((ref.2 n).mpr (eq ▸ div)), ?_, div⟩
    by_contra h
    have idx : n=2*(n/2) := by omega
    apply miss
    rw [idx] at hit ⊢
    exact (primitive_even_returns d _ cop).mp hit
  · rintro ⟨ne,odd,div⟩
    refine ⟨(per.2 n).mpr div,fun hit => ?_⟩
    obtain ⟨dbl,_⟩ := (primitive_period_dichotomy hd cop per ref).resolve_left ne
    have even : 2 ∣ n := dvd_trans (dbl ▸ dvd_mul_right 2 p) ((ref.2 n).mp hit)
    omega

theorem sampled_reference_difference {d a b p q : ℕ} (hd : 0<d) (cop : a.gcd b=1)
    (per : ExactPeriod d (a,b) p) (ref : ExactPeriod d (referenceSeed a b) q) (s : ℕ) :
    (∃ j, Returns d (a,b) (s*j) ∧ ¬Returns d (referenceSeed a b) (s*j)) ↔ p≠q ∧ s%2=1 := by
  simp only [reference_return_difference hd cop per ref]
  constructor
  · rintro ⟨j,ne,odd,_⟩
    rw [Nat.mul_mod] at odd
    refine ⟨ne, ?_⟩
    by_contra h
    have zero : s%2=0 := by omega
    simp [zero] at odd
  · rintro ⟨ne,odd⟩
    have hp := ((primitive_period_dichotomy hd cop per ref).resolve_left ne).2
    exact ⟨p,ne,by rw [Nat.mul_mod,odd,hp],dvd_mul_left p s⟩

theorem first_distinguishing_observation {d a b p q s : ℕ} (hd : 0<d) (cop : a.gcd b=1)
    (per : ExactPeriod d (a,b) p) (ref : ExactPeriod d (referenceSeed a b) q)
    (short : p≠q) (stride : s%2=1) :
    let t := p / p.gcd s
    0<t ∧ Returns d (a,b) (s*t) ∧ ¬Returns d (referenceSeed a b) (s*t) ∧
      ∀ j, 0<j → Returns d (a,b) (s*j) → t≤j := by
  let t := p / p.gcd s
  have sampled : SampledPeriod d (a,b) s t := (sampled_period_formula per s t).mpr rfl
  have dt : t ∣ p := (sampled.2 p).mp ((per.2 _).mpr (dvd_mul_left p s))
  have hp := ((primitive_period_dichotomy hd cop per ref).resolve_left short).2
  have ht : t%2=1 := by
    by_contra h
    have even := dvd_trans (by omega : 2 ∣ t) dt
    omega
  have hit := (sampled.2 t).mpr (dvd_refl _)
  have miss := ((reference_return_difference hd cop per ref _).mpr
    ⟨short,by rw [Nat.mul_mod,stride,ht],(per.2 _).mp hit⟩).2
  exact ⟨sampled.1,hit,miss,fun j pos h => Nat.le_of_dvd pos ((sampled.2 j).mp h)⟩

private theorem lcm_four_residue (p : ℕ) :
    Nat.lcm 4 p = if p%4=0 then p else if p%4=2 then 2*p else 4*p := by
  have balance := Nat.gcd_mul_lcm 4 p
  rw [Nat.gcd_rec 4 p] at balance
  have bound : p%4<4 := Nat.mod_lt _ (by decide)
  interval_cases h : p%4 <;> norm_num at balance ⊢ <;> omega

/-- Given the Fibonacci period modulo a, decide every Lucas period claim modulo 5a. -/
theorem lucas_fivefold_period_by_residue {a p : ℕ} (ha : 0<a)
    (fib : ExactPeriod a (0,1) p) (n : ℕ) :
    ExactPeriod (5*a) (2,1) n ↔ n=(if p%4=0 then p else if p%4=2 then 2*p else 4*p) := by
  have luc := lucas_fivefold_period_formula ha fib
  rw [lcm_four_residue] at luc
  exact ⟨fun h => exact_period_unique h luc, fun h => h ▸ luc⟩

theorem lucas_eightfold_preimage {a : ℕ} (ha : 0<a) (k : ℕ) :
    ExactPeriod (5*a) (2,1) (8*k) ↔ ExactPeriod a (0,1) (8*k) := by
  obtain ⟨p,hp,_,test⟩ := bounded_exact_period a ha (0,1)
  have fib : ExactPeriod a (0,1) p := ⟨hp,test⟩
  have same : ExactPeriod a (0,1) (8*k) ↔ 8*k=p :=
    ⟨fun h => exact_period_unique h fib, fun h => h ▸ fib⟩
  rw [lucas_fivefold_period_by_residue ha fib,same]
  split <;> first | rfl | (split <;> omega)

theorem lucas_odd_quarter_preimage {a : ℕ} (ha : 0<a) (k : ℕ) :
    let t := 2*k+1
    ExactPeriod (5*a) (2,1) (4*t) ↔
      ExactPeriod a (0,1) t ∨ ExactPeriod a (0,1) (2*t) ∨ ExactPeriod a (0,1) (4*t) := by
  dsimp only
  obtain ⟨p,hp,_,test⟩ := bounded_exact_period a ha (0,1)
  have fib : ExactPeriod a (0,1) p := ⟨hp,test⟩
  have same (s : ℕ) : ExactPeriod a (0,1) s ↔ s=p :=
    ⟨fun h => exact_period_unique h fib, fun h => h ▸ fib⟩
  simp only [lucas_fivefold_period_by_residue ha fib,same]
  split <;> first | omega | (split <;> omega)

theorem lucas_eightfold_modulus_test {d : ℕ} (hd : 0<d) (k : ℕ) :
    ExactPeriod d (2,1) (8*k) ↔ ExactPeriod (d/d.gcd 5) (0,1) (8*k) := by
  by_cases div : 5 ∣ d
  · obtain ⟨a,rfl⟩ := div
    have g : (5*a).gcd 5=5 := Nat.gcd_eq_right (dvd_mul_right 5 a)
    simpa [g] using lucas_eightfold_preimage (a:=a) (by omega) k
  · have cop := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr div).symm
    simpa [cop.gcd_eq_one] using lucas_period_coprime_five hd cop (8*k)

theorem zero_shift_iff (d r n : ℕ) (hit : d ∣ Nat.fib r) :
    d ∣ Nat.fib (r+n) ↔ d ∣ Nat.fib n := by
  have forward (m : ℕ) (h : d ∣ Nat.fib m) : d ∣ Nat.fib (r+m) := by
    have eq := congrArg Prod.fst (zero_shift d r m hit)
    rw [fib_pair,fib_pair] at eq
    change Nat.fib (r+m)%d=(Nat.fib (r+1)*Nat.fib m)%d at eq
    exact Nat.dvd_of_mod_eq_zero (eq.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h _)))
  refine ⟨fun h => ?_,forward n⟩
  have h4 := forward _ (forward _ (forward _ h))
  have eq := (fib_sequence_shift_iff d (r*4)).mpr (four_blocks_return d r hit) n
  rw [show r*4+n=r+(r+(r+(r+n))) by omega] at eq
  exact Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr h4))

theorem first_hit_zero_iff {d r : ℕ} (first : FirstHit d r) (n : ℕ) :
    d ∣ Nat.fib n ↔ r ∣ n := by
  have blocks (k t : ℕ) : d ∣ Nat.fib (r*k+t) ↔ d ∣ Nat.fib t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r*(k+1)+t=r+(r*k+t) by ring,zero_shift_iff d r _ first.2.1,ih]
  have h := blocks (n/r) (n%r)
  have eq : r*(n/r)+n%r=n := by have := Nat.mod_add_div n r; omega
  rw [eq] at h
  rw [h, Nat.dvd_iff_mod_eq_zero (m:=r) (n:=n)]
  by_cases hz : n%r=0
  · simp [hz]
  · have bound := Nat.mod_lt n first.1
    exact ⟨fun hit => by have := first.2.2 _ (by omega) hit; omega, fun e => (hz e).elim⟩

/-- Number of Fibonacci terms divisible by d at indices t+1 through t+h. -/
def zeroCount (d t h : ℕ) := residueSum h (fun j => if d ∣ Nat.fib (t+j) then 1 else 0)

theorem zero_window_count {d r : ℕ} (first : FirstHit d r) (t h : ℕ) :
    zeroCount d t h=(t+h)/r-t/r := by
  have eq := quotient_telescope h r t
  simp only [zeroCount,first_hit_zero_iff first]
  omega

theorem zero_cycle_count {d r p : ℕ} (first : FirstHit d r) (per : ExactPeriod d (0,1) p) (t : ℕ) :
    zeroCount d t p=p/r := by
  have div := rank_divides_return first ((per.2 p).mpr (dvd_refl _))
  rw [zero_window_count first,Nat.add_div_of_dvd_left div,Nat.add_sub_cancel_left]

theorem zero_cycle_multiplicity {d r p : ℕ} (first : FirstHit d r) (per : ExactPeriod d (0,1) p) (t : ℕ) :
    zeroCount d t p=1 ∨ zeroCount d t p=2 ∨ zeroCount d t p=4 := by
  rw [zero_cycle_count first per]
  rcases rank_period_options first per with e|e|e <;> simp [e,Nat.div_self first.1, Nat.mul_div_cancel_left _ first.1]

theorem rank_single_test {d r : ℕ} (hd : 2<d) (first : FirstHit d r) :
    ExactPeriod d (0,1) (if r%2=1 then 4*r else if Nat.fib (r+1)%d=1%d then r else 2*r) := by
  obtain ⟨p,hp,_,test⟩ := bounded_exact_period d (by omega) (0,1)
  have per : ExactPeriod d (0,1) p := ⟨hp,test⟩
  split
  · rename_i odd
    obtain ⟨k,h⟩ : ∃k,r=2*k+1 := ⟨r/2,by omega⟩
    subst r
    simpa [odd_rank_period hd first per,Nat.mul_comm] using per
  · have h : r=2*(r/2) := by omega
    have even : Returns d (0,1) (r*2) := by
      conv in r*2 => rw [h]
      exact even_hit_double_return d _ (h ▸ first.2.1)
    have one := zero_block_return d r 1 first.2.1
    simp only [Nat.mul_one,pow_one,Nat.ModEq] at one
    simpa [rank_period_decision first per,one,even,Nat.mul_comm] using per

private theorem split_lcm_two (q : ℕ) :
    Nat.lcm 2 q = if q%2=1 then 2*q else q := by
  by_cases h : q%2=1
  · have cop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simp [h, cop.lcm_eq_mul]
  · have even : 2 ∣ q := by omega
    simp [h, Nat.lcm_eq_right even]

/-- A nonzero seed can lose only a single factor of two from the full period. -/
theorem prime_nonzero_period_dichotomy {d a b q p : ℕ} (pr : d.Prime) (hd : 2<d)
    (five : d.Coprime 5) (nz : ¬(d∣a ∧ d∣b)) (seed : ExactPeriod d (a,b) q)
    (full : ExactPeriod d (0,1) p) : q=p ∨ (q%2=1 ∧ p=2*q) := by
  rcases prime_seed_period_alternatives pr nz seed with fib|⟨s,_,root,ord⟩
  · exact Or.inl (exact_period_unique fib full)
  · have eq := exact_period_unique full (single_root_period hd five root ord)
    rw [split_lcm_two] at eq
    split at eq <;> omega

theorem prime_short_period_iff {d q p : ℕ} (pr : d.Prime) (hd : 2<d)
    (five : d.Coprime 5) (full : ExactPeriod d (0,1) p) (short : q<p) :
    (∃ a b, ¬(d∣a ∧ d∣b) ∧ ExactPeriod d (a,b) q) ↔
    q%2=1 ∧ p=2*q ∧ ∃ s<d, s*s ≡ 1+s [MOD d] ∧ ScalarOrder d s q := by
  constructor
  · rintro ⟨a,b,nz,seed⟩
    rcases prime_nonzero_period_dichotomy pr hd five nz seed full with same|⟨odd,twice⟩
    · omega
    refine ⟨odd,twice,?_⟩
    rcases prime_seed_period_alternatives pr nz seed with fib|root
    · have := exact_period_unique fib full; omega
    · exact root
  · rintro ⟨_,_,root⟩
    exact (prime_nonzero_period_spectrum pr q).2 (Or.inr root)

theorem prime_period_four_rigidity {d a b p : ℕ} (pr : d.Prime) (hd : 2<d)
    (five : d.Coprime 5) (nz : ¬(d∣a ∧ d∣b)) (full : ExactPeriod d (0,1) p)
    (four : 4∣p) : ExactPeriod d (a,b) p := by
  obtain ⟨q,hq,_,hits⟩ := bounded_exact_period d pr.pos (a,b)
  have seed : ExactPeriod d (a,b) q := ⟨hq,hits⟩
  rcases prime_nonzero_period_dichotomy pr hd five nz seed full with eq|other
  · exact eq ▸ seed
  · omega

theorem prime_odd_root_spectrum {d s q : ℕ} (pr : d.Prime) (hd : 2<d) (five : d.Coprime 5)
    (root : s*s ≡ 1+s [MOD d]) (order : ScalarOrder d s q) (odd : q%2=1) (k : ℕ) :
    (∃ a b, ExactPeriod d (a,b) k) ↔ k=1 ∨ k=q ∨ k=2*q := by
  have full := single_root_period hd five root order
  rw [split_lcm_two,ite_eq_left odd] at full
  constructor
  · rintro ⟨a,b,seed⟩
    by_cases zero : d∣a ∧ d∣b
    · exact Or.inl (exact_period_unique seed ((seed_period_one_iff ..).2 zero))
    · rcases prime_nonzero_period_dichotomy pr hd five zero seed full with h|h <;> omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,0,(seed_period_one_iff ..).2 ⟨dvd_zero _,dvd_zero _⟩⟩
    · exact ⟨1,s,(geometric_seed_period root _).2 order⟩
    · exact ⟨0,1,full⟩

/-- A coprime seed returning at the largest odd-return modulus works at every
modulus admitting a coprime seed of that exact period. -/
theorem odd_maximum_seed_test (k a b d : ℕ) (hd : 0 < d) (cop : Nat.gcd a b = 1)
    (hit : Returns (oddPrimitiveFactor (2*k+1)) (a,b) (2*k+1)) :
    ExactPeriod d (a,b) (2*k+1) ↔ ∃ u v, Nat.gcd u v = 1 ∧ ExactPeriod d (u,v) (2*k+1) := by
  constructor
  · exact fun h => ⟨a,b,cop,h⟩
  · intro possible
    obtain ⟨div,ref⟩ := (odd_primitive_exact_moduli (k:=k) hd).1 possible
    exact (primitive_odd_period_test hd cop (by omega : (2*k+1)%2=1)).2
      ⟨return_project div _ _ hit,ref⟩

theorem odd_universal_seed (k : ℕ) :
    ∃ a b, Nat.gcd a b = 1 ∧ ∀ d, 0 < d →
      (ExactPeriod d (a,b) (2*k+1) ↔ ∃ u v, Nat.gcd u v = 1 ∧ ExactPeriod d (u,v) (2*k+1)) := by
  obtain ⟨a,b,cop,hit⟩ := (odd_primitive_return_moduli (oddPrimitiveFactor (2*k+1)) k).2 (dvd_refl _)
  exact ⟨a,b,cop,fun d hd => odd_maximum_seed_test k a b d hd cop hit⟩

/-- A primitive row admits nonnegative Bezout coefficients modulo any positive modulus. -/
theorem coprime_row_coefficients (u v m : ℕ) (hu : 0 < u) (hm : 0 < m) (cop : u.gcd v=1) :
    ∃ x y l : ℕ, x*u+y*v=1+m*l := by
  have le : u.pred*v.pred≤1+m*(u*v) := by
    have a := Nat.mul_le_mul (Nat.pred_le u) (Nat.pred_le v)
    have b := Nat.le_mul_of_pos_left (u*v) hm
    omega
  obtain ⟨x,y,f⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le u v (1+m*(u*v))
    (by simp [cop]) le
  exact ⟨x,y,u*v,f⟩

/-- Two displacement tests are equivalent to a shifted coordinate and a diagonal test. -/
theorem displacement_row_reduction (d g u v h x y l a b : ℕ)
    (det : u*(u+v)=v*v+h) (coeff : x*u+y*v=1+h*l) :
    (d ∣ g*(u*a+v*b) ∧ d ∣ g*(v*a+(u+v)*b)) ↔
    (d ∣ g*((x*v+y*(u+v))*b+a) ∧ d ∣ (g*h)*b) := by
  let A:=g*(u*a+v*b)
  let B:=g*(v*a+(u+v)*b)
  let C:=g*((x*v+y*(u+v))*b+a)
  let D:=(g*h)*b
  let W:=(g*h)*a
  have wa : W+v*B=(u+v)*A := by dsimp [W,B,A]; linear_combination (g*a)*det.symm
  have db : D+v*A=u*B := by dsimp [D,A,B]; linear_combination (g*b)*det.symm
  have cf : C+l*W=x*A+y*B := by dsimp [C,W,A,B]; linear_combination (g*a)*coeff.symm
  have af : A+(v*l+y)*D=u*C := by
    dsimp [A,D,C]; linear_combination (g*b*v)*coeff.symm + (g*b*y)*det.symm
  have bf : B+((u+v)*l)*D=v*C+x*D := by
    dsimp [B,D,C]; linear_combination (g*b*(u+v))*coeff.symm + (g*b*x)*det
  have strip {n m z : ℕ} (eq : n+m=z) (dm : d ∣ m) (dz : d ∣ z) : d ∣ n :=
    (Nat.dvd_add_left dm).mp (eq ▸ dz)
  change (d ∣ A ∧ d ∣ B) ↔ (d ∣ C ∧ d ∣ D)
  constructor
  · rintro ⟨da,dy⟩
    have dw := strip wa (dvd_mul_of_dvd_right dy _) (dvd_mul_of_dvd_right da _)
    exact ⟨strip cf (dvd_mul_of_dvd_right dw _) (dvd_add (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right dy _)),
      strip db (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right dy _)⟩
  · rintro ⟨dc,dd⟩
    exact ⟨strip af (dvd_mul_of_dvd_right dd _) (dvd_mul_of_dvd_right dc _),
      strip bf (dvd_mul_of_dvd_right dd _) (dvd_add (dvd_mul_of_dvd_right dc _) (dvd_mul_of_dvd_right dd _))⟩

theorem odd_return_grid_test (k : ℕ) : ∃ s : ℕ, ∀ d a b : ℕ,
    Returns d (a,b) (2*k+1) ↔
    d ∣ returnGcd (2*k+1)*(s*b+a) ∧ d ∣ oddPrimitiveFactor (2*k+1)*b := by
  let n:=2*k+1
  let g:=returnGcd n
  obtain ⟨u,v,h,_,hp,unit,fu,cv,det,_,val⟩ := odd_matrix_data k
  have up : 0 < u := by
    by_contra! bad
    have uz : u=0 := by omega
    simp [uz] at det
    omega
  obtain ⟨x,y,l,coeff⟩ := coprime_row_coefficients u v h up hp unit
  refine ⟨x*v+y*(u+v),?_⟩
  intro d a b
  rw [seed_return_displacements,fu,cv,val]
  change (d ∣ a*(g*u)+b*(g*v) ∧ d ∣ b*(g*u)+(a+b)*(g*v)) ↔ _
  rw [show a*(g*u)+b*(g*v)=g*(u*a+v*b) by ring,
    show b*(g*u)+(a+b)*(g*v)=g*(v*a+(u+v)*b) by ring]
  exact displacement_row_reduction d g u v h x y l a b det coeff

theorem return_population_odd {d : ℕ} (hd : 0 < d) (k : ℕ) :
    returnPopulation d (2*k+1)=d.gcd (returnGcd (2*k+1))*d.gcd (oddPrimitiveFactor (2*k+1)) := by
  obtain ⟨s,test⟩ := odd_return_grid_test k
  simpa only [returnPopulation,test] using
    shifted_grid_population hd (returnGcd (2*k+1)) (oddPrimitiveFactor (2*k+1)) (fun b => s*b)

/-- Evaluate the fixed-pair count by gcds, using the parity of the step and half-step. -/
def fixedPairCount (d n : ℕ) : ℕ :=
  if n % 2 = 1 then d.gcd (returnGcd n) * d.gcd (oddPrimitiveFactor n)
  else if (n/2) % 2 = 1 then (d.gcd (orbit next (2,1) (n/2)).1)^2
  else d.gcd (Nat.fib (n/2)) * d.gcd (5*Nat.fib (n/2))

theorem return_population_formula {d : ℕ} (hd : 0 < d) (n : ℕ) :
    returnPopulation d n = fixedPairCount d n := by
  unfold fixedPairCount
  split_ifs with odd half
  · have eq : n = 2*(n/2)+1 := by omega
    simpa only [← eq] using return_population_odd hd (n/2)
  · have a : 2*(n/4)+1 = n/2 := by omega
    have b : 2*(n/2) = n := by omega
    simpa only [a,b] using return_population_four_plus_two hd (n/4)
  · have a : 2*(n/4) = n/2 := by omega
    have b : 2*(n/2) = n := by omega
    simpa only [a,b] using return_population_four_mul hd (n/4)

/-- Count returns at n among the seeds missing every index in cuts. -/
def excludedPopulation (d n : ℕ) (cuts : List ℕ) : ℕ :=
  gridSum d fun a b => if Returns d (a,b) n ∧ (cuts.any fun k => decide (Returns d (a,b) k)) = false then 1 else 0

/-- Evaluate an exclusion list using only return counts and gcds of indices. -/
def exclusionCount (d n : ℕ) : List ℕ → ℕ
  | [] => fixedPairCount d n
  | k :: ks => exclusionCount d n ks - exclusionCount d (n.gcd k) ks

theorem return_exclusion_balance {d : ℕ} (hd : 0 < d) (n k : ℕ) (ks : List ℕ) :
    excludedPopulation d n (k :: ks) + excludedPopulation d (n.gcd k) ks =
      excludedPopulation d n ks := by
  unfold excludedPopulation
  rw [grid_add]
  apply congrArg (gridSum d)
  funext a b
  simp only [List.any_cons,seed_return_gcd hd]
  by_cases rn : Returns d (a,b) n <;> by_cases rk : Returns d (a,b) k <;>
    simp [rn,rk]

theorem return_exclusion_count {d : ℕ} (hd : 0 < d) (n : ℕ) (ks : List ℕ) :
    exclusionCount d n ks = excludedPopulation d n ks := by
  induction ks generalizing n with
  | nil => simp [exclusionCount,← return_population_formula hd,excludedPopulation,returnPopulation]
  | cons k ks ih =>
    simp only [exclusionCount,ih]
    have := return_exclusion_balance hd n k ks
    omega

theorem exact_population_sieve {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (ks : List ℕ)
    (cuts : ∀ k, k ∈ ks ↔ ∃ t : ℕ, t.Prime ∧ n=k*t) :
    exactPopulation d n = exclusionCount d n ks := by
  rw [return_exclusion_count hd]
  unfold exactPopulation excludedPopulation
  apply congrArg (gridSum d)
  funext a b
  have cert : (0 < n ∧ Returns d (a,b) n ∧
      (Finset.Ico 1 n).filter (Returns d (a,b)) = ∅) ↔ ExactPeriod d (a,b) n := by
    rw [exact_period_certificate,Finset.filter_eq_empty_iff]
  have primeTest : ExactPeriod d (a,b) n ↔ Returns d (a,b) n ∧
      (ks.any fun k => decide (Returns d (a,b) k)) = false := by
    rw [prime_index_period_test hd hn]
    simp only [List.any_eq_false,decide_eq_true_eq,cuts]
    grind
  simp only [exactReturnBit,cert,primeTest]

/-- The two displacement factors at a fixed step, independent of the modulus. -/
def populationFactors (n : ℕ) : ℕ × ℕ :=
  if n % 2 = 1 then (returnGcd n, oddPrimitiveFactor n)
  else if (n/2) % 2 = 1 then
    let l := (orbit next (2,1) (n/2)).1
    (l,l)
  else (Nat.fib (n/2), 5*Nat.fib (n/2))

theorem return_population_factors {d : ℕ} (hd : 0 < d) (n : ℕ) :
    returnPopulation d n = d.gcd (populationFactors n).1 * d.gcd (populationFactors n).2 := by
  rw [return_population_formula hd]
  unfold fixedPairCount populationFactors
  split_ifs <;> simp [pow_two]

theorem gcd_modulus_lift {d : ℕ} (hd : 0 < d) (s t : ℕ) :
    (d*t).gcd s = d.gcd s * t.gcd (s / d.gcd s) := by
  let g := d.gcd s
  have da : g*(d/g)=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have sb : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have unit : (d/g).Coprime (s/g) := Nat.gcd_div_gcd_div_gcd_of_pos_left hd
  calc
    (d*t).gcd s = (g*((d/g)*t)).gcd (g*(s/g)) := by rw [← Nat.mul_assoc,da,sb]
    _ = _ := by rw [Nat.gcd_mul_left,unit.gcd_mul_left_cancel t]

theorem return_population_lift {d t : ℕ} (hd : 0 < d) (ht : 0 < t) (n : ℕ) :
    returnPopulation (d*t) n = returnPopulation d n *
      (t.gcd ((populationFactors n).1 / d.gcd (populationFactors n).1) *
       t.gcd ((populationFactors n).2 / d.gcd (populationFactors n).2)) := by
  rw [return_population_factors (Nat.mul_pos hd ht),return_population_factors hd,
    gcd_modulus_lift hd,gcd_modulus_lift hd]
  ac_rfl

theorem return_population_coprime_product {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (unit : d.Coprime t) (n : ℕ) :
    returnPopulation (d*t) n = returnPopulation d n * returnPopulation t n := by
  simp only [return_population_factors (Nat.mul_pos hd ht),return_population_factors hd,
    return_population_factors ht,unit.mul_gcd]
  ac_rfl

theorem return_population_prime_multiplier {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (n : ℕ) :
    returnPopulation (d*p) n = returnPopulation d n ∨
    returnPopulation (d*p) n = returnPopulation d n*p ∨
    returnPopulation (d*p) n = returnPopulation d n*p^2 := by
  have factor (x : ℕ) : p.gcd x=1 ∨ p.gcd x=p :=
    (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left ..)
  rw [return_population_lift hd hp.pos]
  rcases factor ((populationFactors n).1 / d.gcd (populationFactors n).1) with e|e <;>
    rcases factor ((populationFactors n).2 / d.gcd (populationFactors n).2) with f|f <;>
    simp [e,f,pow_two]

theorem population_factors_ordered {n : ℕ} (hn : 0 < n) :
    0 < (populationFactors n).1 ∧ 0 < (populationFactors n).2 ∧
      (populationFactors n).1 ∣ (populationFactors n).2 := by
  unfold populationFactors
  split_ifs with odd half
  · have ix : 2*(n/2)+1=n := by omega
    obtain ⟨_,_,h,gp,hp,_,_,_,_,_,fac⟩ := odd_matrix_data (n/2)
    rw [ix] at gp fac
    simp [fac,gp,hp]
  · have mono := Nat.fib_mono (by omega : n/2 ≤ n/2+1)
    have pos := Nat.fib_pos.mpr (by omega : 0 < n/2+1)
    simp only [lucas_half_trace, dvd_refl, and_true, and_self]
    omega
  · have pos := Nat.fib_pos.mpr (by omega : 0 < n/2)
    simp [pos]

/-- Recover the square of the smaller gcd from a product with the unreduced input. -/
theorem population_count_square {x : ℕ} (hx : 0 < x) (s : ℕ) :
    (x*x.gcd s).gcd (s*s) = x.gcd s*x.gcd s := by
  let g := x.gcd s
  let a := x/g
  let b := s/g
  have xa : g*a=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have sb : g*b=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have unit : a.Coprime b := Nat.gcd_div_gcd_div_gcd_of_pos_left hx
  change (x*g).gcd (s*s)=g*g
  have left : x*g=(g*g)*a := by rw [← xa]; ac_rfl
  have right : s*s=(g*g)*(b*b) := by rw [← sb]; ac_rfl
  rw [left,right,Nat.gcd_mul_left,(unit.mul_right unit).gcd_eq_one,Nat.mul_one]

theorem return_population_signature {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (returnPopulation d n).gcd ((populationFactors n).1*(populationFactors n).1) =
      d.gcd (populationFactors n).1*d.gcd (populationFactors n).1 := by
  let s := (populationFactors n).1
  let u := (populationFactors n).2
  have nested : (d.gcd u).gcd s=d.gcd s := by
    rw [Nat.gcd_assoc,Nat.gcd_eq_right (population_factors_ordered hn).2.2]
  rw [return_population_factors hd]
  change (d.gcd s*d.gcd u).gcd (s*s)=_
  simpa only [nested,Nat.mul_comm (d.gcd u) (d.gcd s)] using
    population_count_square (Nat.gcd_pos_of_pos_left u hd) s

theorem return_population_equal_iff {d e n : ℕ} (hd : 0 < d) (he : 0 < e) (hn : 0 < n) :
    returnPopulation d n=returnPopulation e n ↔ d.gcd (populationFactors n).2=e.gcd (populationFactors n).2 := by
  let s := (populationFactors n).1
  let u := (populationFactors n).2
  change _ ↔ d.gcd u=e.gcd u
  have nested (k : ℕ) : (k.gcd u).gcd s=k.gcd s := by
    rw [Nat.gcd_assoc,Nat.gcd_eq_right (population_factors_ordered hn).2.2]
  constructor
  · intro eq
    have sq := return_population_signature hd hn
    rw [eq,return_population_signature he hn] at sq
    have same : d.gcd s=e.gcd s := by dsimp [s]; nlinarith
    rw [return_population_factors hd,return_population_factors he] at eq
    change d.gcd s*d.gcd u=e.gcd s*e.gcd u at eq
    rw [← same] at eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left s hd) eq
  · intro eq
    have small := congrArg (fun z : ℕ => z.gcd s) eq
    change (d.gcd u).gcd s=(e.gcd u).gcd s at small
    rw [nested,nested] at small
    rw [return_population_factors hd,return_population_factors he]
    change d.gcd s*d.gcd u=e.gcd s*e.gcd u
    rw [small,eq]

theorem return_population_maximum {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    returnPopulation d n ≤ (populationFactors n).1*(populationFactors n).2 ∧
    (returnPopulation d n=(populationFactors n).1*(populationFactors n).2 ↔ (populationFactors n).2 ∣ d) := by
  obtain ⟨hs,hu,div⟩ := population_factors_ordered hn
  have peak := return_population_factors hu n
  rw [Nat.gcd_eq_right div,Nat.gcd_self] at peak
  constructor
  · rw [return_population_factors hd]
    exact Nat.mul_le_mul (Nat.gcd_le_right _ hs) (Nat.gcd_le_right _ hu)
  · rw [← peak,return_population_equal_iff hd hu hn,Nat.gcd_self,Nat.gcd_eq_right_iff_dvd]

theorem return_population_modulus_period {n : ℕ} (hn : 0 < n) (h : ℕ) :
    (∀ d : ℕ, 0 < d → returnPopulation (d+h) n=returnPopulation d n) ↔ (populationFactors n).2 ∣ h := by
  let u := (populationFactors n).2
  have hu : 0 < u := (population_factors_ordered hn).2.1
  constructor
  · intro all
    have eq := (return_population_equal_iff (by omega : 0 < u+h) hu hn).mp (all u hu)
    change (u+h).gcd u=u.gcd u at eq
    simpa [Nat.add_comm u h,Nat.gcd_eq_right_iff_dvd] using eq
  · rintro ⟨k,hk⟩ d hd
    apply (return_population_equal_iff (by omega : 0 < d+h) hd hn).mpr
    simp [hk,Nat.mul_comm]

theorem return_population_inverse_class {d e n : ℕ} (hd : 0 < d) (he : 0 < e) (hn : 0 < n)
    (div : e ∣ (populationFactors n).2) :
    returnPopulation d n=e*e.gcd (populationFactors n).1 ↔ d.gcd (populationFactors n).2=e := by
  have reduced := return_population_factors he n
  rw [Nat.gcd_eq_left div,Nat.mul_comm] at reduced
  rw [← reduced,return_population_equal_iff hd he hn,Nat.gcd_eq_left div]

end FibonacciPeriods
