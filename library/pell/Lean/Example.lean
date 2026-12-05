import Mathlib
namespace PellLab
-- The norm of (a+b√d)(c+e√d) is the product of the norms.
theorem norm_composition (a b c e d : ℤ) :
    (a*c+d*b*e)^2 - d*(a*e+b*c)^2 = (a^2-d*b^2)*(c^2-d*e^2) := by ring

theorem pell_compose (a b c e d : ℤ)
    (h1 : a^2-d*b^2=1) (h2 : c^2-d*e^2=1) :
    (a*c+d*b*e)^2 - d*(a*e+b*c)^2 = 1 := by
  rw [norm_composition, h1, h2]
  norm_num

theorem pell_next (a b : ℤ) (h : a^2-2*b^2=1) :
    (3*a+4*b)^2 - 2*(2*a+3*b)^2 = 1 := by
  nlinarith [h]

theorem pell_example : (17 : ℤ)^2 - 2*12^2 = 1 := by norm_num

/-- Integer coefficients of (a + b√d)^n. -/
def unitPower (d a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let z := unitPower d a b n
    (z.1*a+d*z.2*b, z.1*b+z.2*a)

theorem power_norm (d a b : ℤ) (n : ℕ) :
    (unitPower d a b n).1^2 - d*(unitPower d a b n).2^2 = (a^2-d*b^2)^n := by
  induction n with
  | zero => simp [unitPower]
  | succ n ih =>
    dsimp only [unitPower]
    rw [norm_composition, ih, pow_succ (a^2-d*b^2) n]

theorem power_positive (d a b : ℤ) (hd : 0 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    1 ≤ (unitPower d a b n).1 ∧ 0 ≤ (unitPower d a b n).2 := by
  induction n with
  | zero => simp [unitPower]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih
    dsimp only [unitPower]
    constructor
    · nlinarith [mul_nonneg (by linarith : 0 ≤ a-1) (by linarith : 0 ≤ (unitPower d a b n).1),
        mul_nonneg (mul_nonneg hd hy) (by linarith : 0 ≤ b)]
    · positivity

theorem power_height_strict (d a b : ℤ) (hd : 0 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    StrictMono (fun n => (unitPower d a b n).2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨hx,hy⟩ := power_positive d a b hd ha hb n
  dsimp only [unitPower]
  nlinarith [mul_nonneg (by linarith : 0 ≤ b-1) (by linarith : 0 ≤ (unitPower d a b n).1),
    mul_nonneg hy (by linarith : 0 ≤ a-1)]

theorem power_height_bound (d a b : ℤ) (hd : 0 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    (n : ℤ) ≤ (unitPower d a b n).2 := by
  induction n with
  | zero => simp [unitPower]
  | succ n ih =>
    have h := (power_height_strict d a b hd ha hb) (Nat.lt_succ_self n)
    change (unitPower d a b n).2 < (unitPower d a b (n+1)).2 at h
    omega

theorem power_injective (d a b : ℤ) (hd : 0 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Injective (unitPower d a b) := by
  intro m n h
  exact (power_height_strict d a b hd ha hb).injective (congrArg Prod.snd h)

theorem pell_unbounded (d a b : ℤ) (hd : 0 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (unit : a^2-d*b^2=1) (bound : ℕ) :
    ∃ x y : ℤ, 1 ≤ x ∧ (bound : ℤ) < y ∧ x^2-d*y^2=1 := by
  let n := bound+1
  refine ⟨(unitPower d a b n).1, (unitPower d a b n).2, (power_positive d a b hd ha hb n).1, ?_, ?_⟩
  · have h := power_height_bound d a b hd ha hb n
    dsimp [n] at *
    omega
  · simpa [unit] using power_norm d a b n

theorem pell_two_unbounded (bound : ℕ) :
    ∃ x y : ℤ, 1 ≤ x ∧ (bound : ℤ) < y ∧ x^2-2*y^2=1 :=
  pell_unbounded 2 3 2 (by decide) (by decide) (by decide) (by decide) bound

theorem silver_descent (x y : ℤ) (hx : 0 ≤ x) (hy : 0 < y)
    (h : x^2-2*y^2=1 ∨ x^2-2*y^2= -1) :
    0 ≤ 2*y-x ∧ 0 ≤ x-y ∧ x-y < y ∧
    (2*y-x)^2-2*(x-y)^2 = -(x^2-2*y^2) := by
  have lo : y ≤ x := by
    by_contra! bad
    have gap := mul_pos (by omega : 0 < y-x) (by omega : 0 < y+x)
    rcases h with h | h <;> nlinarith [sq_nonneg (y-1)]
  have hi : x < 2*y := by
    by_contra! bad
    have gap := mul_nonneg (by omega : 0 ≤ x-2*y) (by omega : 0 ≤ x+2*y)
    rcases h with h | h <;> nlinarith [sq_nonneg (y-1)]
  refine ⟨by omega, by omega, by omega, by ring⟩

private theorem silver_exists (k : ℕ) : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → y.toNat = k →
    (x^2-2*y^2=1 ∨ x^2-2*y^2= -1) → ∃ n, unitPower 2 1 1 n = (x,y) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y hx hy height unit
    by_cases z : y = 0
    · subst y
      have one : x = 1 := by
        rcases unit with h | h
        · simp at h
          omega
        · nlinarith [sq_nonneg x]
      exact ⟨0, by simp [unitPower, one]⟩
    · obtain ⟨hx',hy',smaller,flip⟩ := silver_descent x y hx (by omega) unit
      have sign : (2*y-x)^2-2*(x-y)^2=1 ∨ (2*y-x)^2-2*(x-y)^2= -1 := by omega
      obtain ⟨n,hn⟩ := ih (x-y).toNat (by omega) (2*y-x) (x-y) hx' hy' rfl sign
      exact ⟨n+1, by simp [unitPower, hn]; constructor <;> ring⟩

theorem silver_classification (x y : ℤ) :
    (0 ≤ x ∧ 0 ≤ y ∧ (x^2-2*y^2=1 ∨ x^2-2*y^2= -1)) ↔
      ∃! n, unitPower 2 1 1 n = (x,y) := by
  constructor
  · rintro ⟨hx,hy,h⟩
    obtain ⟨n,hn⟩ := silver_exists y.toNat x y hx hy rfl h
    exact ⟨n, hn, fun m hm => power_injective 2 1 1 (by decide) (by decide) (by decide) (hm.trans hn.symm)⟩
  · rintro ⟨n,hn,_⟩
    have pos := power_positive 2 1 1 (by decide) (by decide) (by decide) n
    have unit := power_norm 2 1 1 n
    rw [hn] at pos unit
    norm_num at unit
    have sign : ∀ k : ℕ, (-1:ℤ)^k = 1 ∨ (-1:ℤ)^k = -1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]
    exact ⟨by simpa using (le_trans (by decide : (0:ℤ) ≤ 1) pos.1), pos.2, by rw [unit]; exact sign n⟩

theorem silver_even_power (n : ℕ) : unitPower 2 1 1 (2*n) = unitPower 2 3 2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [unitPower, ih]
    apply Prod.ext <;> dsimp <;> ring

theorem silver_odd_norm (k : ℕ) :
    (unitPower 2 1 1 (2*k+1)).1^2 - 2*(unitPower 2 1 1 (2*k+1)).2^2 = -1 := by
  rw [power_norm, pow_succ, pow_mul]
  norm_num

theorem pell_two_classification (x y : ℤ) :
    (0 ≤ x ∧ 0 ≤ y ∧ x^2-2*y^2=1) ↔ ∃! k, unitPower 2 3 2 k = (x,y) := by
  constructor
  · rintro ⟨hx,hy,unit⟩
    obtain ⟨n,hn,_⟩ := (silver_classification x y).mp ⟨hx,hy,Or.inl unit⟩
    have even : n = 2*(n/2) := by
      by_contra bad
      have odd : 2*(n/2)+1=n := by omega
      have neg := silver_odd_norm (n/2)
      rw [odd, hn] at neg
      change x^2-2*y^2 = -1 at neg
      omega
    have witness : unitPower 2 3 2 (n/2) = (x,y) := by rw [← silver_even_power, ← even, hn]
    exact ⟨_, witness, fun k hk => power_injective 2 3 2 (by decide) (by decide) (by decide) (hk.trans witness.symm)⟩
  · rintro ⟨n,hn,_⟩
    have pos := power_positive 2 3 2 (by decide) (by decide) (by decide) n
    have unit := power_norm 2 3 2 n
    rw [hn] at pos unit
    exact ⟨le_trans (by decide : (0:ℤ) ≤ 1) pos.1, pos.2, by norm_num at unit; exact unit⟩

theorem pell_two_signed (x y : ℤ) :
    x^2-2*y^2=1 ↔ ∃! k, unitPower 2 3 2 k = (|x|,|y|) := by
  simpa [abs_nonneg, sq_abs] using pell_two_classification |x| |y|

theorem pell_two_negative (x y : ℤ) :
    x^2-2*y^2= -1 ↔ ∃! k, unitPower 2 1 1 (2*k+1) = (|x|,|y|) := by
  constructor
  · intro unit
    have sign : |x|^2-2*|y|^2= -1 := by simpa only [sq_abs] using unit
    obtain ⟨n,hn,_⟩ := (silver_classification |x| |y|).mp ⟨abs_nonneg x, abs_nonneg y, Or.inr sign⟩
    have odd : 2*(n/2)+1 = n := by
      by_contra bad
      have even : n = 2*(n/2) := by omega
      rw [even, silver_even_power] at hn
      have pos := power_norm 2 3 2 (n/2)
      rw [hn] at pos
      norm_num [sq_abs] at pos
      omega
    have witness : unitPower 2 1 1 (2*(n/2)+1) = (|x|,|y|) := by rw [odd, hn]
    refine ⟨_, witness, fun j hj => ?_⟩
    have eq := power_injective 2 1 1 (by decide) (by decide) (by decide) (hj.trans witness.symm)
    omega
  · rintro ⟨k,hk,_⟩
    have neg := silver_odd_norm k
    simpa [hk, sq_abs] using neg

/-- Coefficients of the n-th power of t + √(t²+1). -/
def nearPower (t : ℤ) := unitPower (t^2+1) t 1

theorem near_norm (t : ℤ) (n : ℕ) :
    (nearPower t n).1^2-(t^2+1)*(nearPower t n).2^2=(-1:ℤ)^n := by
  unfold nearPower; rw [power_norm,show t^2-(t^2+1)*1^2=(-1:ℤ) by ring]

theorem near_descent (t x y : ℤ) (ht : 1≤t) (hx : 0≤x) (hy : 0<y)
    (h : |x^2-(t^2+1)*y^2|=1) :
    let v := x-t*y
    0≤v ∧ 2*t*v≤y ∧ v<y ∧ 0≤y-t*v ∧
      (y-t*v)^2-(t^2+1)*v^2= -(x^2-(t^2+1)*y^2) := by
  let v := x-t*y
  have unit := abs_le.mp h.le
  have ty : 0 < t*y := mul_pos (by omega) hy
  have lo : 0≤v := by
    by_contra! bad
    have gap := mul_pos (show 0<t*y-x by dsimp [v] at bad; omega) (show 0<t*y+x by omega)
    nlinarith [mul_nonneg (show 0≤y-1 by omega) (show 0≤y+1 by omega)]
  have eq : v^2+y*(2*t*v-y)=x^2-(t^2+1)*y^2 := by dsimp [v]; ring
  have half : 2*t*v≤y := by
    by_contra! bad
    have hv : v≠0 := by intro z; rw [z,mul_zero] at bad; omega
    have prod := mul_pos hy (show 0<2*t*v-y by omega)
    nlinarith [mul_pos (show 0<v by omega) (show 0<v by omega)]
  have mono := mul_nonneg (show 0≤t-1 by omega) lo
  change 0≤v ∧ 2*t*v≤y ∧ v<y ∧ 0≤y-t*v ∧ _
  exact ⟨lo,half,by nlinarith,by nlinarith,by ring⟩

private theorem near_exists (t : ℤ) (ht : 1≤t) (k : ℕ) : ∀ x y : ℤ,
    0≤x → 0≤y → y.toNat=k → |x^2-(t^2+1)*y^2|=1 → ∃ n, nearPower t n=(x,y) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y hx hy height h
    by_cases z : y=0
    · subst y
      have h1 : x^2=1 := by simpa [abs_of_nonneg (sq_nonneg x)] using h
      have one : x=1 := by nlinarith [mul_self_nonneg (x-1)]
      exact ⟨0,by simp [nearPower,unitPower,one]⟩
    · let v := x-t*y
      obtain ⟨lo,_,small,pos,flip⟩ := near_descent t x y ht hx (by omega) h
      have sign : |(y-t*v)^2-(t^2+1)*v^2|=1 := by rw [flip,abs_neg,h]
      obtain ⟨n,hn⟩ := ih v.toNat (by dsimp [v]; omega) (y-t*v) v pos lo rfl sign
      refine ⟨n+1,?_⟩
      change (((nearPower t n).1*t+(t^2+1)*(nearPower t n).2*1),
        (nearPower t n).1*1+(nearPower t n).2*t)=(x,y)
      rw [hn]; apply Prod.ext <;> dsimp [v] <;> ring

theorem near_classification (t x y : ℤ) (ht : 1≤t) :
    |x^2-(t^2+1)*y^2|=1 ↔ ∃! n, nearPower t n=(|x|,|y|) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := near_exists t ht |y|.toNat |x| |y| (abs_nonneg _) (abs_nonneg _) rfl (by simpa only [sq_abs] using h)
    exact ⟨n,hn,fun j hj => power_injective _ t 1 (by positivity) ht (by decide) (hj.trans hn.symm)⟩
  · rintro ⟨n,hn,_⟩
    have norm := congrArg abs (near_norm t n)
    simpa [hn,abs_pow] using norm

theorem near_even_power (t : ℤ) (k : ℕ) :
    nearPower t (2*k)=unitPower (t^2+1) (2*t^2+1) (2*t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    unfold nearPower at *
    simp only [unitPower,ih]; apply Prod.ext <;> dsimp <;> ring

private theorem near_sign (t : ℤ) (k p : ℕ) :
    (nearPower t (2*k+p)).1^2-(t^2+1)*(nearPower t (2*k+p)).2^2=(-1:ℤ)^p := by
  rw [near_norm,pow_add,pow_mul]; norm_num

theorem near_parity (t x y : ℤ) (ht : 1≤t) (p : ℕ) (hp : p<2) :
    x^2-(t^2+1)*y^2=(-1:ℤ)^p ↔ ∃! k, nearPower t (2*k+p)=(|x|,|y|) := by
  constructor
  · intro h
    have unit : |x^2-(t^2+1)*y^2|=1 := by rw [h,abs_pow]; norm_num
    obtain ⟨n,hn,_⟩ := (near_classification t x y ht).mp unit
    have sign := near_sign t (n/2) (n%2)
    rw [show 2*(n/2)+n%2=n by omega,hn] at sign
    simp only [sq_abs] at sign
    have parity : n%2=p := by
      have cases : n%2=0 ∨ n%2=1 := by omega
      rcases cases with he|he <;> interval_cases p <;> norm_num [he] at h sign ⊢ <;> omega
    have eq : 2*(n/2)+p=n := by omega
    refine ⟨n/2,by change nearPower t (2*(n/2)+p)=_; rwa [eq],?_⟩
    intro j hj
    have hjn := power_injective (t^2+1) t 1 (by positivity) ht (by decide) (hj.trans hn.symm)
    omega
  · rintro ⟨k,hk,_⟩; simpa only [hk,sq_abs] using near_sign t k p

theorem near_positive (t x y : ℤ) (ht : 1≤t) :
    x^2-(t^2+1)*y^2=1 ↔ ∃! k, unitPower (t^2+1) (2*t^2+1) (2*t) k=(|x|,|y|) := by
  simpa [near_even_power] using near_parity t x y ht 0 (by decide)

theorem near_recurrence (t : ℤ) (n : ℕ) :
    nearPower t (n+2) =
      (2*t*(nearPower t (n+1)).1+(nearPower t n).1,
       2*t*(nearPower t (n+1)).2+(nearPower t n).2) := by
  simp only [nearPower,unitPower]; apply Prod.ext <;> dsimp <;> ring

theorem near_growth (t : ℤ) (ht : 1≤t) (n : ℕ) :
    (2*t)^n ≤ (nearPower t (n+1)).2 := by
  induction n with
  | zero => simp [nearPower,unitPower]
  | succ n ih =>
    have pos := (power_positive (t^2+1) t 1 (by positivity) ht (by decide) n).2
    change 0 ≤ (nearPower t n).2 at pos
    rw [near_recurrence, pow_succ]
    exact le_trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left ih (show 0≤2*t by omega)) (le_add_of_nonneg_right pos)

def nearBack (t : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  let v := z.1-t*z.2
  (z.2-t*v,v)

theorem near_previous (t : ℤ) (n : ℕ) : nearBack t (nearPower t (n+1))=nearPower t n := by
  unfold nearBack nearPower; simp only [unitPower]; apply Prod.ext <;> dsimp <;> ring

def nearSteps (t : ℤ) : ℕ → ℤ × ℤ → ℕ
  | 0, _ => 0
  | fuel+1, z => if z.2=0 then 0 else nearSteps t fuel (nearBack t z)+1

theorem near_steps_power (t : ℤ) (ht : 1≤t) (n fuel : ℕ) (enough : n≤fuel) :
    nearSteps t fuel (nearPower t n)=n := by
  induction n generalizing fuel with
  | zero => cases fuel <;> rfl
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have height := power_height_bound (t^2+1) t 1 (by positivity) ht (by decide) (n+1)
      have nz : (nearPower t (n+1)).2 ≠ 0 := by unfold nearPower; omega
      simp only [nearSteps,nz,ite_false,near_previous,ih f (by omega)]

def nearIndex (t x y : ℤ) := nearSteps t |y|.toNat (|x|,|y|)

theorem near_index_exact (t x y : ℤ) (ht : 1≤t) (n : ℕ) (h : nearPower t n=(|x|,|y|)) :
    nearIndex t x y=n := by
  have height := power_height_bound (t^2+1) t 1 (by positivity) ht (by decide) n
  change (n:ℤ)≤(nearPower t n).2 at height
  rw [h] at height
  unfold nearIndex; rw [← h]; apply near_steps_power t ht; omega

theorem near_index_spec (t x y : ℤ) (ht : 1≤t) :
    nearPower t (nearIndex t x y)=(|x|,|y|) ↔ |x^2-(t^2+1)*y^2|=1 := by
  constructor
  · intro hn
    have eq := congrArg abs (near_norm t (nearIndex t x y))
    simpa [hn,abs_pow] using eq
  · intro h
    obtain ⟨n,hn,_⟩ := (near_classification t x y ht).mp h
    rwa [near_index_exact t x y ht n hn]

theorem near_ten_example : nearIndex 3 (-117) 37=3 ∧ nearPower 3 3=(117,37) := by decide

/-- Coefficients of the n-th power of t + √(t²−1). -/
def belowPower (t : ℤ) := unitPower (t^2-1) t 1

theorem below_norm (t : ℤ) (n : ℕ) :
    (belowPower t n).1^2-(t^2-1)*(belowPower t n).2^2=1 := by
  unfold belowPower; rw [power_norm,show t^2-(t^2-1)*1^2=1 by ring,one_pow]

theorem below_descent (t x y : ℤ) (ht : 2≤t) (hx : 0≤x) (hy : 0<y)
    (h : |x^2-(t^2-1)*y^2|=1) :
    let v := t*y-x
    0≤v ∧ v<y ∧ (2*t-1)*v≤y ∧ 0≤y-t*v ∧
      (y-t*v)^2-(t^2-1)*v^2=x^2-(t^2-1)*y^2 := by
  let v := t*y-x
  have unit := abs_le.mp h.le
  have ty := mul_pos (show 0<t by omega) hy
  have yy : 1≤y*y := by nlinarith [mul_nonneg (show 0≤y-1 by omega) (show 0≤y+1 by omega)]
  have lo : 0≤v := by
    by_contra! bad
    have gap := mul_pos (show 0<x-t*y by dsimp [v] at bad; omega) (show 0<x+t*y by omega)
    nlinarith
  have small : v<y := by
    by_contra! bad
    have gap := mul_nonneg (show 0≤(t-1)*y-x by dsimp [v] at bad; linarith)
      (show 0≤(t-1)*y+x by nlinarith [mul_nonneg (show 0≤t-1 by omega) hy.le])
    nlinarith [mul_nonneg (show 0≤t-2 by omega) (show 0≤y*y by omega)]
  have eq : v^2-y*(2*t*v-y)=x^2-(t^2-1)*y^2 := by dsimp [v]; ring
  have shrink : (2*t-1)*v≤y := by
    by_contra! bad
    have hv : 0<v := by
      by_contra! z; have zero : v=0 := by omega
      rw [zero,mul_zero] at bad; omega
    have a := mul_nonneg hy.le (show 0≤2*t*v-y-v-1 by linarith)
    have b := mul_nonneg hv.le (show 0≤y-v-1 by omega)
    nlinarith
  have mono := mul_nonneg (show 0≤t-1 by omega) lo
  exact ⟨lo,small,shrink,by nlinarith,by ring⟩

private theorem below_exists (t : ℤ) (ht : 2≤t) (k : ℕ) : ∀ x y : ℤ,
    0≤x → 0≤y → y.toNat=k → |x^2-(t^2-1)*y^2|=1 → ∃ n, belowPower t n=(x,y) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y hx hy height h
    by_cases z : y=0
    · subst y
      have h1 : x^2=1 := by simpa [abs_of_nonneg (sq_nonneg x)] using h
      have one : x=1 := by nlinarith [sq_nonneg (x-1)]
      exact ⟨0,by simp [belowPower,unitPower,one]⟩
    · let v := t*y-x
      obtain ⟨lo,small,_,pos,same⟩ := below_descent t x y ht hx (by omega) h
      have sign : |(y-t*v)^2-(t^2-1)*v^2|=1 := by rw [same,h]
      obtain ⟨n,hn⟩ := ih v.toNat (by dsimp [v]; omega) (y-t*v) v pos lo rfl sign
      refine ⟨n+1,?_⟩
      change ((belowPower t n).1*t+(t^2-1)*(belowPower t n).2*1,
        (belowPower t n).1*1+(belowPower t n).2*t)=(x,y)
      rw [hn]; apply Prod.ext <;> dsimp [v] <;> ring

theorem below_classification (t x y : ℤ) (ht : 2≤t) :
    x^2-(t^2-1)*y^2=1 ↔ ∃! n, belowPower t n=(|x|,|y|) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := below_exists t ht |y|.toNat |x| |y| (abs_nonneg _) (abs_nonneg _) rfl (by simp [sq_abs,h])
    exact ⟨n,hn,fun j hj => power_injective _ t 1 (by nlinarith [sq_nonneg (t-1)]) (by omega) (by decide) (hj.trans hn.symm)⟩
  · rintro ⟨n,hn,_⟩; simpa only [hn,sq_abs] using below_norm t n

theorem below_negative_impossible (t x y : ℤ) (ht : 2≤t) : x^2-(t^2-1)*y^2≠ -1 := by
  intro h
  obtain ⟨n,hn⟩ := below_exists t ht |y|.toNat |x| |y| (abs_nonneg _) (abs_nonneg _) rfl (by simp [sq_abs,h])
  have pos := below_norm t n
  simp only [hn,sq_abs,h] at pos
  omega

theorem below_recurrence (t : ℤ) (n : ℕ) :
    belowPower t (n+2) =
      (2*t*(belowPower t (n+1)).1-(belowPower t n).1,
       2*t*(belowPower t (n+1)).2-(belowPower t n).2) := by
  simp only [belowPower,unitPower]; apply Prod.ext <;> dsimp <;> ring

/-- Change the square-root coefficient when the radicand absorbs a square. -/
def scaleY (s : ℤ) (z : ℤ × ℤ) := (z.1,s*z.2)

theorem power_scale (d s a b : ℤ) (n : ℕ) :
    scaleY s (unitPower (d*s^2) a b n)=unitPower d a (s*b) n := by
  induction n with
  | zero => simp [scaleY,unitPower]
  | succ n ih =>
    simp only [unitPower,← ih,scaleY]; apply Prod.ext <;> dsimp <;> ring

theorem below_lift (t : ℤ) (k : ℕ) :
    nearPower t (2*k)=scaleY (2*t) (belowPower (2*t^2+1) k) := by
  unfold belowPower
  rw [show (2*t^2+1)^2-1=(t^2+1)*(2*t)^2 by ring,power_scale,near_even_power,mul_one]

theorem near_height_multiple (t x y : ℤ) (ht : 1≤t) (h : x^2-(t^2+1)*y^2=1) : 2*t ∣ y := by
  obtain ⟨k,hk,_⟩ := (near_parity t x y ht 0 (by decide)).mp (by simpa using h)
  simp only [Nat.add_zero,below_lift] at hk
  have ab : 2*t ∣ |y| := ⟨(belowPower (2*t^2+1) k).2,(congrArg Prod.snd hk).symm⟩
  simpa using ab

theorem near_below_correspondence (t x y : ℤ) (ht : 1≤t) :
    x^2-(t^2+1)*y^2=1 ↔ ∃! z : ℤ, y=(2*t)*z ∧ x^2-((2*t^2+1)^2-1)*z^2=1 := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := near_height_multiple t x y ht h
    refine ⟨z,⟨hz,?_⟩,?_⟩
    · rw [hz] at h; nlinarith only [h]
    · rintro w ⟨hw,_⟩
      exact mul_left_cancel₀ (show 2*t≠0 by omega) (hw.symm.trans hz)
  · rintro ⟨z,⟨rfl,h⟩,_⟩; nlinarith only [h]

theorem below_fifteen_example : belowPower 4 3=(244,63) ∧ (244:ℤ)^2-15*63^2=1 := by decide

/-- T_n(t) uses initial values 1,t. U_(n-1)(t) uses 0,1, including n=0. -/
def chebRec (t u v : ℤ) : ℕ → ℤ
  | 0 => u
  | 1 => v
  | n+2 => 2*t*chebRec t u v (n+1)-chebRec t u v n

abbrev chebT (t : ℤ) := chebRec t 1 t
abbrev chebS (t : ℤ) := chebRec t 0 1

theorem below_chebyshev (t : ℤ) (n : ℕ) :
    belowPower t n = (chebT t n,chebS t n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [belowPower,unitPower,chebT,chebS,chebRec]
  | more n h k => rw [below_recurrence,h,k]; rfl

theorem pell_chebyshev_coordinates (d a b : ℤ) (norm : a^2-d*b^2=1) (n : ℕ) :
    unitPower d a b n=(chebT a n,b*chebS a n) := by
  have eq : a^2-1=d*b^2 := by linarith
  have scale := power_scale d b a 1 n
  rw [← eq,← belowPower,below_chebyshev,mul_one] at scale
  exact scale.symm

theorem chebyshev_pell_identity (t : ℤ) (n : ℕ) :
    (chebT t n)^2-(t^2-1)*(chebS t n)^2=1 := by
  simpa only [below_chebyshev] using below_norm t n

theorem chebyshev_pell_classification (t x y : ℤ) (ht : 2≤t) :
    x^2-(t^2-1)*y^2=1 ↔ ∃! n, (chebT t n,chebS t n)=(|x|,|y|) := by
  simpa only [below_chebyshev] using below_classification t x y ht

theorem near_even_chebyshev (t : ℤ) (k : ℕ) :
    nearPower t (2*k)=(chebT (2*t^2+1) k,2*t*chebS (2*t^2+1) k) := by
  rw [below_lift,below_chebyshev]; rfl

theorem pell_power_add (d a b : ℤ) (m n : ℕ) :
    unitPower d a b (m+n) =
      ((unitPower d a b m).1*(unitPower d a b n).1+d*(unitPower d a b m).2*(unitPower d a b n).2,
       (unitPower d a b m).1*(unitPower d a b n).2+(unitPower d a b m).2*(unitPower d a b n).1) := by
  induction n with
  | zero => simp [unitPower]
  | succ n ih =>
    rw [Nat.add_succ,unitPower,ih,unitPower]
    apply Prod.ext <;> dsimp <;> ring

theorem pell_power_multiply_index (d a b : ℤ) (m n : ℕ) :
    unitPower d a b (m*n)=unitPower d (unitPower d a b m).1 (unitPower d a b m).2 n := by
  induction n with
  | zero => simp [unitPower]
  | succ n ih => rw [Nat.mul_succ,pell_power_add,ih,unitPower]

theorem chebyshev_composition (t : ℤ) (m n : ℕ) :
    chebT t (m*n)=chebT (chebT t m) n ∧
    chebS t (m*n)=chebS t m*chebS (chebT t m) n := by
  have h := pell_power_multiply_index (t^2-1) t 1 m n
  change belowPower t (m*n)=unitPower _ (belowPower t m).1 (belowPower t m).2 n at h
  rw [below_chebyshev,below_chebyshev,pell_chebyshev_coordinates _ _ _ (chebyshev_pell_identity t m)] at h
  exact Prod.mk.inj h

theorem chebyshev_triple_factor (t : ℤ) (n : ℕ) :
    (chebT t (n*3))^2-1=((chebT t n)^2-1)*(4*(chebT t n)^2-1)^2 := by
  rw [(chebyshev_composition t n 3).1]
  simp [chebT,chebRec]; ring

theorem chebyshev_index_eighteen :
    chebT 7 9=chebT 2 18 ∧
    ∀ n, belowPower 2 n=(9863382151,5694626340) ↔ n=18 := by
  have witness : belowPower 2 18=(9863382151,5694626340) := by decide
  constructor
  · exact (chebyshev_composition 2 2 9).1.symm
  · intro n
    rw [← witness]
    exact ⟨fun h => power_injective 3 2 1 (by decide) (by decide) (by decide) h, fun h => h ▸ rfl⟩

theorem chebyshev_polynomial_eval (t : ℤ) (n : ℕ) :
    chebT t n=(Polynomial.Chebyshev.T ℤ n).eval t ∧
    chebS t n=(Polynomial.Chebyshev.U ℤ ((n:ℤ)-1)).eval t := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT,chebS,chebRec,Polynomial.Chebyshev.U_neg_one]
  | one => simp [chebT,chebS,chebRec]
  | more n h k =>
    have step := Polynomial.Chebyshev.U_add_two ℤ ((n:ℤ)-1)
    rw [show (n:ℤ)-1+2=n+2-1 by omega,show (n:ℤ)-1+1=n+1-1 by omega] at step
    push_cast at k ⊢
    rw [Polynomial.Chebyshev.T_add_two,step]
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    exact ⟨by rw [← k.1,← h.1]; rfl,by rw [← k.2,← h.2]; rfl⟩

theorem pell_33_fundamental :
    (23:ℤ)^2-33*4^2=1 ∧ ∀ x y : ℤ, 0≤x → 0<y → x^2-33*y^2=1 → 4≤y := by
  refine ⟨by decide,?_⟩
  intro x y hx hy h
  by_contra! bound
  interval_cases y
  all_goals first | (by_cases h' : x≤5 <;> nlinarith) | (by_cases h' : x≤11 <;> nlinarith) |
    (by_cases h' : x≤17 <;> nlinarith)

theorem smooth_index_nine_witness :
    chebT 23 9=2*(229568340458699:ℤ)+1 ∧
    ∀ n, unitPower 33 23 4 n=(459136680917399,79925437177380) ↔ n=9 := by
  have witness : unitPower 33 23 4 9=(459136680917399,79925437177380) := by decide
  refine ⟨by decide,?_⟩
  intro n
  rw [← witness]
  exact ⟨fun h => power_injective 33 23 4 (by decide) (by decide) (by decide) h,fun h => h ▸ rfl⟩

theorem smooth_index_nine_factorization :
    (229568340458699:ℤ)*229568340458700 =
      2^2*3^7*5^2*11*37^4*47^2*71^2*179^2*181^2 := by decide

theorem smooth_index_nine_prime_bound :
    Nat.Prime 181 ∧ 181 ∣ (229568340458699*229568340458700 : ℕ) ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ 229568340458699*229568340458700 → p≤181 := by
  refine ⟨by norm_num,by decide,?_⟩
  intro p prime hit
  have factor : (229568340458699*229568340458700 : ℕ)=
      2^2*3^7*5^2*11*37^4*47^2*71^2*179^2*181^2 := by decide
  rw [factor] at hit
  simp only [prime.dvd_mul] at hit
  rcases hit with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals first | apply Nat.le_trans (Nat.le_of_dvd (by decide) (prime.dvd_of_dvd_pow h)); decide |
    exact Nat.le_trans (Nat.le_of_dvd (by decide) h) (by decide)

/-- (N,z) with N(N+1)=c(c+1)z², advanced by one Pell multiplication. -/
def consecutivePower (c : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | n+1 =>
    let (u,v) := consecutivePower c n
    ((2*c+1)*u + 2*c*(c+1)*v + c, 2*u+1 + (2*c+1)*v)

theorem consecutive_product_coordinates (c : ℤ) (n : ℕ) :
    (2*(consecutivePower c n).1+1,(consecutivePower c n).2) =
      (chebT (2*c+1) n,chebS (2*c+1) n) := by
  rw [← below_chebyshev]
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ = (_, _)
    simp only [consecutivePower,belowPower] at ih ⊢
    rw [← ih]
    apply Prod.ext <;> dsimp <;> ring

theorem consecutive_product_norm (c : ℤ) (n : ℕ) :
    (consecutivePower c n).1*((consecutivePower c n).1+1)=c*(c+1)*(consecutivePower c n).2^2 := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj (consecutive_product_coordinates c n)
  have h := chebyshev_pell_identity (2*c+1) n
  rw [← hx,← hy] at h
  linarith only [h]

theorem consecutive_product_classification (c u v : ℤ) (hc : 1≤c) (hu : 0≤u) (hv : 0≤v) :
    u*(u+1)=c*(c+1)*v^2 ↔ ∃! n, consecutivePower c n=(u,v) := by
  have equiv (n : ℕ) : (chebT (2*c+1) n,chebS (2*c+1) n)=(2*u+1,v) ↔ consecutivePower c n=(u,v) := by
    rw [← consecutive_product_coordinates]
    cases consecutivePower c n with
    | mk x y => simp only [Prod.mk.injEq]; constructor <;> rintro ⟨h,j⟩ <;> exact ⟨by omega,j⟩
  have h := chebyshev_pell_classification (2*c+1) (2*u+1) v (by omega)
  rw [abs_of_nonneg (by omega : 0≤2*u+1),abs_of_nonneg hv] at h
  simp only [equiv] at h
  rw [← h]
  constructor <;> intro eq <;> linarith only [eq]

theorem consecutive_product_composition (c : ℤ) (m n : ℕ) :
    consecutivePower c (m*n) =
      ((consecutivePower (consecutivePower c m).1 n).1,
       (consecutivePower c m).2*(consecutivePower (consecutivePower c m).1 n).2) := by
  obtain ⟨xm,ym⟩ := Prod.mk.inj (consecutive_product_coordinates c m)
  obtain ⟨xn,yn⟩ := Prod.mk.inj (consecutive_product_coordinates (consecutivePower c m).1 n)
  obtain ⟨xmn,ymn⟩ := Prod.mk.inj (consecutive_product_coordinates c (m*n))
  obtain ⟨tx,sy⟩ := chebyshev_composition (2*c+1) m n
  rw [← xm,← xn,← xmn] at tx
  rw [← xm,← ym,← yn,← ymn] at sy
  exact Prod.ext (by dsimp; omega) sy

theorem consecutive_product_index_bound (c : ℤ) (hc : 1≤c) (n : ℕ) :
    c*(n:ℤ) ≤ (consecutivePower c n).1 ∧ (n:ℤ) ≤ (consecutivePower c n).2 := by
  induction n with
  | zero => simp [consecutivePower]
  | succ n ih =>
    rcases h : consecutivePower c n with ⟨u,v⟩
    rw [h] at ih
    obtain ⟨hu,hv⟩ := ih
    have pos : 0≤u := le_trans (mul_nonneg (by omega) (by positivity)) hu
    have posv : 0≤v := le_trans (by positivity : 0≤(n:ℤ)) hv
    simp only [consecutivePower,h,Nat.cast_succ]
    constructor
    · nlinarith only [hu,mul_nonneg (by omega : 0≤c) pos,
        mul_nonneg (mul_nonneg (by omega : 0≤c) (by omega : 0≤c+1)) posv]
    · nlinarith only [hv,pos,mul_nonneg (by omega : 0≤c) posv]

theorem consecutive_product_square_quotient (c : ℤ) (m n : ℕ) :
    let u := (consecutivePower c m).1
    let w := (consecutivePower c (m*n)).1
    w*(w+1)=u*(u+1)*(consecutivePower u n).2^2 := by
  simpa only [consecutive_product_composition] using
    consecutive_product_norm (consecutivePower c m).1 n

theorem consecutive_product_cone (c : ℤ) (hc : 1≤c) (n : ℕ) :
    c*(consecutivePower c n).2 ≤ (consecutivePower c n).1 ∧
    (consecutivePower c n).1 ≤ (c+1)*(consecutivePower c n).2 := by
  induction n with
  | zero => simp [consecutivePower]
  | succ n ih =>
    rcases eq : consecutivePower c n with ⟨u,v⟩
    rw [eq] at ih
    rcases ih with ⟨lo,hi⟩
    simp only at lo hi
    have hv : 0≤v := by linarith
    have cv := mul_nonneg (by omega : 0≤c) hv
    simp only [consecutivePower,eq]
    constructor <;> nlinarith only [lo,hv,cv]

theorem consecutive_product_growth_step (c : ℤ) (hc : 1≤c) (n : ℕ) :
    (4*c+1)*(4*(consecutivePower c n).1+1) ≤ 4*(consecutivePower c (n+1)).1+1 ∧
    4*(consecutivePower c (n+1)).1+1 ≤ (4*c+3)*(4*(consecutivePower c n).1+1) := by
  rcases eq : consecutivePower c n with ⟨u,v⟩
  obtain ⟨lo,hi⟩ := consecutive_product_cone c hc n
  rw [eq] at lo hi
  simp only at lo hi
  simp only [consecutivePower,eq]
  constructor
  · nlinarith only [mul_nonneg (by omega : 0≤c) (sub_nonneg.mpr hi)]
  · nlinarith only [mul_nonneg (by omega : 0≤c+1) (sub_nonneg.mpr lo)]

theorem consecutive_product_height_window (c : ℤ) (hc : 1≤c) (n : ℕ) :
    (4*c+1)^n ≤ 4*(consecutivePower c n).1+1 ∧
    4*(consecutivePower c n).1+1 ≤ (4*c+3)^n := by
  induction n with
  | zero => simp [consecutivePower]
  | succ n ih =>
    obtain ⟨lo,hi⟩ := consecutive_product_growth_step c hc n
    simp only [pow_succ']
    exact ⟨le_trans (mul_le_mul_of_nonneg_left ih.1 (by omega)) lo,
      le_trans hi (mul_le_mul_of_nonneg_left ih.2 (by omega))⟩

theorem consecutive_product_support (S : ℤ → Prop) (mul : ∀ x y, S (x*y) ↔ S x ∧ S y)
    (c : ℤ) (n : ℕ) :
    (S (consecutivePower c n).1 ∧ S ((consecutivePower c n).1+1)) ↔
    S c ∧ S (c+1) ∧ S (consecutivePower c n).2 := by
  rw [← mul, consecutive_product_norm, pow_two]
  simp only [mul]
  tauto

theorem consecutive_product_support_multiple (S : ℤ → Prop) (mul : ∀ x y, S (x*y) ↔ S x ∧ S y)
    (c : ℤ) (m n : ℕ) (h : S (consecutivePower c (m*n)).1 ∧ S ((consecutivePower c (m*n)).1+1)) :
    S (consecutivePower c m).1 ∧ S ((consecutivePower c m).1+1) := by
  have prod := (mul ..).mpr h
  rw [consecutive_product_square_quotient] at prod
  exact (mul ..).mp ((mul ..).mp prod).1

def consecutiveJoin (c : ℤ) (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1+q.1+2*p.1*q.1+2*c*(c+1)*p.2*q.2, (2*p.1+1)*q.2+(2*q.1+1)*p.2)

theorem consecutive_product_add (c : ℤ) (m n : ℕ) :
    consecutivePower c (m+n) = consecutiveJoin c (consecutivePower c m) (consecutivePower c n) := by
  induction n with
  | zero => simp [consecutivePower, consecutiveJoin]
  | succ n ih =>
    rw [Nat.add_succ, consecutivePower, ih, consecutivePower]
    apply Prod.ext <;> dsimp [consecutiveJoin] <;> ring

theorem consecutive_product_double (c : ℤ) (n : ℕ) :
    let (u,v) := consecutivePower c n
    consecutivePower c (n+n) = (4*u*(u+1), 2*(2*u+1)*v) := by
  have norm := consecutive_product_norm c n
  rw [consecutive_product_add]
  cases eq : consecutivePower c n with
  | mk u v =>
    rw [eq] at norm
    dsimp [consecutiveJoin] at *
    apply Prod.ext <;> dsimp
    · linarith only [norm]
    · ring

theorem consecutive_product_odd_squares (c : ℤ) (n : ℕ) :
    let (u,v) := consecutivePower c n
    let w := (consecutivePower c (n+n+1)).1
    w = c*(2*u+1+2*(c+1)*v)^2 ∧ w+1 = (c+1)*(2*u+1+2*c*v)^2 := by
  have norm := consecutive_product_norm c n
  have dbl := consecutive_product_double c n
  cases eq : consecutivePower c n with
  | mk u v =>
    rw [eq] at dbl norm
    dsimp at dbl norm ⊢
    rw [consecutivePower, dbl]
    dsimp
    constructor
    · linear_combination 4*(c+1)*norm
    · linear_combination 4*c*norm

theorem consecutive_product_order (c : ℤ) (hc : 1 ≤ c) (m n : ℕ) :
    (consecutivePower c m).1 < (consecutivePower c n).1 ↔ m<n := by
  apply StrictMono.lt_iff_lt (f := fun k : ℕ => (consecutivePower c k).1)
  apply strictMono_nat_of_lt_succ
  intro k
  have lo := (consecutive_product_growth_step c hc k).1
  have u := (consecutive_product_index_bound c hc k).1
  have nonneg := mul_nonneg (by omega : 0≤c) (Int.natCast_nonneg k)
  have pos : 0 < c*(4*(consecutivePower c k).1+1) := mul_pos (by omega) (by omega)
  nlinarith only [lo,pos]

theorem consecutive_product_index_bracket (c H : ℤ) (hc : 1≤c) (n m : ℕ)
    (lo : (consecutivePower c n).1 ≤ H) (hi : H < (consecutivePower c (n+1)).1) :
    (consecutivePower c m).1 ≤ H ↔ m≤n := by
  have left := consecutive_product_order c hc n m
  have next := consecutive_product_order c hc m (n+1)
  omega

private theorem consecutive_doubled_coords (c : ℤ) (h : ℕ) :
    (consecutivePower c (h+h)).1 = 4*(consecutivePower c h).1*((consecutivePower c h).1+1) ∧
    (consecutivePower c (h+h)).2 = 2*(2*(consecutivePower c h).1+1)*(consecutivePower c h).2 := by
  have dbl := consecutive_product_double c h
  cases eq : consecutivePower c h with
  | mk u v => rw [eq] at dbl; simp only at dbl; simp [dbl]

theorem consecutive_multiplier_odd (c : ℤ) (t : ℕ) :
    ∃ z : ℤ, (consecutivePower c (2*t+1)).2=2*z+1 := by
  have dbl := consecutive_doubled_coords c t
  rw [show 2*t=t+t by omega, consecutivePower]
  cases eq : consecutivePower c (t+t) with
  | mk a b =>
    rw [eq] at dbl
    obtain ⟨_,hb⟩ := dbl
    dsimp at hb ⊢
    refine ⟨a+(2*c+1)*((2*(consecutivePower c t).1+1)*(consecutivePower c t).2), ?_⟩
    rw [hb]; ring

theorem consecutive_multiplier_twos (c : ℤ) (e t : ℕ) :
    ∃ z : ℤ, (consecutivePower c (2^e*(2*t+1))).2 = 2^e*(2*z+1) := by
  induction e with
  | zero => simpa using consecutive_multiplier_odd c t
  | succ e ih =>
    obtain ⟨z,hz⟩ := ih
    let h := 2^e*(2*t+1)
    have idx : 2^(e+1)*(2*t+1)=h+h := by dsimp [h]; rw [pow_succ]; ring
    change (consecutivePower c h).2 = _ at hz
    rw [idx, (consecutive_doubled_coords c h).2, hz, pow_succ]
    refine ⟨(consecutivePower c h).1*(2*z+1)+z, ?_⟩
    ring

theorem consecutive_odd_dyadic_factors (c : ℤ) (t : ℕ) :
    ∃ a b : ℤ, (consecutivePower c (2*t+1)).1=c*(2*a+1)^2 ∧
      (consecutivePower c (2*t+1)).1+1=(c+1)*(2*b+1)^2 := by
  have odd := consecutive_product_odd_squares c t
  rcases eq : consecutivePower c t with ⟨u,v⟩
  rw [eq] at odd
  dsimp at odd
  rw [show 2*t=t+t by omega]
  refine ⟨u+(c+1)*v, u+c*v, ?_⟩
  convert odd using 2 <;> ring

theorem consecutive_even_dyadic_factors (c : ℤ) (e t : ℕ) :
    let n := 2^(e+1)*(2*t+1)
    ∃ a b : ℤ, (consecutivePower c n).1=c*(c+1)*(2^(e+1)*(2*a+1))^2 ∧
      (consecutivePower c n).1+1=(2*b+1)^2 := by
  let h := 2^e*(2*t+1)
  have idx : 2^(e+1)*(2*t+1)=h+h := by dsimp [h]; rw [pow_succ]; ring
  obtain ⟨a,ha⟩ := consecutive_multiplier_twos c e t
  change (consecutivePower c h).2 = _ at ha
  dsimp only
  rw [idx, (consecutive_doubled_coords c h).1]
  have norm := consecutive_product_norm c h
  rw [ha] at norm
  refine ⟨a, (consecutivePower c h).1, ?_, ?_⟩
  · rw [pow_succ]; linear_combination 4*norm
  · ring

theorem dyadic_odd_divisibility (k e : ℕ) (z : ℤ) :
    (2:ℤ)^k ∣ 2^e*(2*z+1) ↔ k≤e := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    cases e with
    | zero =>
      simp only [pow_zero, one_mul]
      constructor
      swap
      · omega
      intro h
      have two : (2:ℤ) ∣ 2^(k+1) := by simp [pow_succ]
      obtain ⟨q,eq⟩ := dvd_trans two h
      omega
    | succ e =>
      rw [pow_succ' (2:ℤ) k,pow_succ' (2:ℤ) e,mul_assoc,mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0), ih]
      omega

theorem consecutive_dyadic_return (c : ℤ) (k e t : ℕ) :
    let n := 2^e*(2*t+1)
    ((2:ℤ)^k ∣ (consecutivePower c n).1 ∧ (2:ℤ)^k ∣ (consecutivePower c n).2) ↔ k≤e := by
  dsimp only
  obtain ⟨z,hz⟩ := consecutive_multiplier_twos c e t
  rw [hz, dyadic_odd_divisibility]
  constructor
  · exact And.right
  · intro le
    refine ⟨?_,le⟩
    cases e with
    | zero =>
      have eq : k=0 := by omega
      simp [eq]
    | succ e =>
      obtain ⟨a,_,lo,_⟩ := consecutive_even_dyadic_factors c e t
      rw [lo, pow_two]
      have div : (2:ℤ)^k ∣ 2^(e+1)*(2*a+1) := dvd_mul_of_dvd_left (pow_dvd_pow 2 le) _
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left div _) _

theorem consecutive_dyadic_return_iff (c : ℤ) (k n : ℕ) :
    ((2:ℤ)^k ∣ (consecutivePower c n).1 ∧ (2:ℤ)^k ∣ (consecutivePower c n).2) ↔
      (2:ℤ)^k ∣ (n:ℤ) := by
  by_cases zero : n=0
  · simp [zero, consecutivePower]
  obtain ⟨e,m,⟨t,odd⟩,eq⟩ := Nat.exists_eq_two_pow_mul_odd zero
  have idx : n=2^e*(2*t+1) := by rw [eq,odd]
  rw [idx]
  push_cast
  exact (consecutive_dyadic_return c k e t).trans (dyadic_odd_divisibility k e (t:ℤ)).symm

theorem consecutive_multiplier_shift (c : ℤ) (m e t : ℕ) :
    let h := 2^e*(2*t+1)
    ∃ z : ℤ, (consecutivePower c (m+h)).2-(consecutivePower c m).2=2^e*(2*z+1) := by
  let h := 2^e*(2*t+1)
  obtain ⟨z,hv⟩ := consecutive_multiplier_twos c e t
  obtain ⟨⟨w,hu⟩,_⟩ := (consecutive_dyadic_return c e e t).mpr le_rfl
  change (consecutivePower c h).1=_ at hu
  change (consecutivePower c h).2=_ at hv
  dsimp only
  change ∃ z : ℤ, (consecutivePower c (m+h)).2-_=_
  refine ⟨(consecutivePower c m).1*(2*z+1)+z+w*(consecutivePower c m).2, ?_⟩
  rw [consecutive_product_add]
  dsimp [consecutiveJoin]
  rw [hu,hv]; ring

theorem consecutive_multiplier_isometry (c : ℤ) (m h k : ℕ) :
    (2:ℤ)^k ∣ (consecutivePower c (m+h)).2-(consecutivePower c m).2 ↔ (2:ℤ)^k ∣ (h:ℤ) := by
  by_cases hz : h=0
  · simp [hz]
  obtain ⟨e,_,⟨t,rfl⟩,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hz
  obtain ⟨z,eq⟩ := consecutive_multiplier_shift c m e t
  rw [eq]
  push_cast
  rw [dyadic_odd_divisibility,dyadic_odd_divisibility]

theorem consecutive_multiplier_phase (c y : ℤ) (k : ℕ) :
    ∃ n : ℕ, n<2^k ∧ (2:ℤ)^k ∣ y-(consecutivePower c n).2 := by
  induction k with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨n,hn,q,hq⟩ := ih
    have shift := consecutive_multiplier_shift c n k 0
    obtain ⟨z,hz⟩ := (show ∃ z : ℤ, (consecutivePower c (n+2^k)).2-(consecutivePower c n).2=2^k*(2*z+1) by simpa using shift)
    by_cases even : 2 ∣ q
    · obtain ⟨j,eq⟩ := even
      exact ⟨n, by rw [pow_succ]; omega, j, by rw [hq,eq,pow_succ]; ring⟩
    · have odd : q=2*(q/2)+1 := by omega
      refine ⟨n+2^k, by rw [pow_succ]; omega, q/2-z, ?_⟩
      rw [pow_succ]
      linear_combination hq - hz + (2:ℤ)^k*odd

theorem consecutive_branch_parity (c : ℤ) (n : ℕ) :
    (2:ℤ) ∣ (consecutivePower c n).1-c*(consecutivePower c n).2 := by
  induction n with
  | zero => simp [consecutivePower]
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    rcases eq : consecutivePower c n with ⟨a,b⟩
    rw [eq] at hq
    dsimp at hq
    refine ⟨q+c*b, ?_⟩
    simp only [consecutivePower,eq]
    linear_combination hq

theorem dyadic_root_separation (k : ℕ) (x a : ℤ) (parity : (2:ℤ) ∣ x-a)
    (hit : (2:ℤ)^k ∣ x*(x+1)-a*(a+1)) : (2:ℤ)^k ∣ x-a := by
  have odd : IsCoprime (2:ℤ) (x+a+1) := by
    obtain ⟨q,hq⟩ := parity
    exact ⟨-(q+a),1,by linarith⟩
  have fac : (x-a)*(x+a+1)=x*(x+1)-a*(a+1) := by ring
  exact (odd.pow_left).dvd_of_dvd_mul_right (fac ▸ hit)

theorem consecutive_dyadic_orbit (c x y : ℤ) (k : ℕ) :
    (∃ n : ℕ, n<2^(k+1) ∧ (2:ℤ)^(k+1) ∣ x-(consecutivePower c n).1 ∧
      (2:ℤ)^(k+1) ∣ y-(consecutivePower c n).2) ↔
    (2:ℤ) ∣ x-c*y ∧ (2:ℤ)^(k+1) ∣ x*(x+1)-c*(c+1)*y^2 := by
  let M : ℤ := 2^(k+1)
  have even : (2:ℤ) ∣ M := by simp [M,pow_succ]
  have transfer (n : ℕ) (hy : M ∣ y-(consecutivePower c n).2) :
      (M ∣ x-(consecutivePower c n).1) ↔ (2:ℤ) ∣ x-c*y ∧ M ∣ x*(x+1)-c*(c+1)*y^2 := by
    let a := (consecutivePower c n).1
    let b := (consecutivePower c n).2
    have norm : a*(a+1)=c*(c+1)*b^2 := consecutive_product_norm c n
    have p : (2:ℤ) ∣ a-c*b := consecutive_branch_parity c n
    have adjust : (2:ℤ) ∣ c*(y-b) := dvd_mul_of_dvd_right (dvd_trans even hy) c
    have diff : M ∣ c*(c+1)*(y+b)*(y-b) := dvd_mul_of_dvd_right hy _
    have eq : x*(x+1)-a*(a+1)=(x*(x+1)-c*(c+1)*y^2)+c*(c+1)*(y+b)*(y-b) := by linear_combination -norm
    change M ∣ x-a ↔ _
    constructor
    · intro h
      constructor
      · convert dvd_sub (dvd_add (dvd_trans even h) p) adjust using 1 <;> ring
      · have hit := dvd_sub (dvd_mul_of_dvd_left h (x+a+1)) diff
        convert hit using 1 <;> linear_combination norm
    · rintro ⟨px,hx⟩
      apply dyadic_root_separation
      · convert dvd_add (dvd_sub px p) adjust using 1 <;> ring
      · rw [eq]; exact dvd_add hx diff
  constructor
  · rintro ⟨n,_,hx,hy⟩; exact (transfer n hy).mp hx
  · intro h
    obtain ⟨n,hn,hy⟩ := consecutive_multiplier_phase c y (k+1)
    exact ⟨n,hn,(transfer n hy).mpr h,hy⟩

/-- One simultaneous Newton step for x(x+1)=A and the inverse of 2x+1. -/
def quadraticLiftStep (A : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  let x := p.1 - p.2 * (p.1 * (p.1+1) - A)
  (x, p.2 * (2 - p.2 * (2*x+1)))

def quadraticLift (A : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | r+1 => quadraticLiftStep A (quadraticLift A r)

theorem quadratic_lift_double (A M x b : ℤ)
    (hf : M ∣ x*(x+1)-A) (hi : M ∣ 1-b*(2*x+1)) :
    let p := quadraticLiftStep A (x,b)
    M^2 ∣ p.1*(p.1+1)-A ∧ M^2 ∣ 1-p.2*(2*p.1+1) ∧ M ∣ p.1-x := by
  obtain ⟨f,hf⟩ := hf
  obtain ⟨i,hi⟩ := hi
  let u := x-b*(x*(x+1)-A)
  have eu : u*(u+1)-A = (x*(x+1)-A)*((1-b*(2*x+1))+b^2*(x*(x+1)-A)) := by dsimp [u]; ring
  have ei : 1-b*(2*u+1) = (1-b*(2*x+1))+2*b^2*(x*(x+1)-A) := by dsimp [u]; ring
  change M^2 ∣ u*(u+1)-A ∧ M^2 ∣ 1-b*(2-b*(2*u+1))*(2*u+1) ∧ M ∣ u-x
  refine ⟨⟨f*(i+b^2*f), ?_⟩, ⟨(i+2*b^2*f)^2, ?_⟩, ⟨-b*f, ?_⟩⟩
  · rw [eu,hf,hi]; ring
  · rw [show 1-b*(2-b*(2*u+1))*(2*u+1)=(1-b*(2*u+1))^2 by ring,ei,hf,hi]; ring
  · dsimp [u]; rw [hf]; ring

theorem quadratic_lift_precision (A : ℤ) (r : ℕ) (ha : 2 ∣ A) :
    let p := quadraticLift A r
    (2:ℤ)^(2^r) ∣ p.1*(p.1+1)-A ∧ (2:ℤ)^(2^r) ∣ 1-p.2*(2*p.1+1) ∧ 2 ∣ p.1 := by
  induction r with
  | zero => simpa [quadraticLift] using ha
  | succ r ih =>
    obtain ⟨hf,hi,hx⟩ := ih
    let p := quadraticLift A r
    have h := quadratic_lift_double A ((2:ℤ)^(2^r)) p.1 p.2 hf hi
    have he : (2:ℤ) ∣ (2:ℤ)^(2^r) := dvd_pow_self _ (by positivity)
    have par := dvd_add (dvd_trans he h.2.2) hx
    have eq : (2:ℤ)^(2^(r+1)) = ((2:ℤ)^(2^r))^2 := by rw [← pow_mul, pow_succ (2:ℕ) r]
    exact ⟨eq ▸ h.1, eq ▸ h.2.1, by simpa [p,quadraticLift] using par⟩

theorem quadratic_lift_branch (A x s : ℤ) (k r : ℕ) (ha : 2 ∣ A) (hk : k ≤ 2^r)
    (hp : 2 ∣ x-s) (hit : (2:ℤ)^k ∣ x*(x+1)-A) :
    let e := (quadraticLift A r).1
    (2:ℤ)^k ∣ x - (if (2:ℤ) ∣ s then e else -1-e) := by
  obtain ⟨hf,_,he⟩ := quadratic_lift_precision A r ha
  have small := dvd_trans (pow_dvd_pow (2:ℤ) hk) hf
  have diff := dvd_sub hit small
  dsimp only
  split_ifs with hs
  · apply dyadic_root_separation
    · omega
    · convert diff using 1 <;> ring
  · apply dyadic_root_separation
    · omega
    · convert diff using 1 <;> ring

theorem consecutive_dyadic_root_recovery (c : ℤ) (n k r : ℕ) (hk : k ≤ 2^r) :
    let u := (consecutivePower c n).1
    let y := (consecutivePower c n).2
    let e := (quadraticLift (c*(c+1)*y^2) r).1
    (2:ℤ)^k ∣ u - (if (2:ℤ) ∣ c*y then e else -1-e) := by
  intro u y e
  have even : (2:ℤ) ∣ c*(c+1) := by
    rcases Int.even_or_odd c with h|h
    · obtain ⟨j,h⟩ := h; exact ⟨j*(c+1),by linear_combination (c+1)*h⟩
    · obtain ⟨j,h⟩ := h; exact ⟨c*(j+1),by linear_combination c*h⟩
  apply quadratic_lift_branch _ _ _ _ _ (dvd_mul_of_dvd_left even _) hk (consecutive_branch_parity c n)
  simp [u,y,consecutive_product_norm]

theorem consecutive_lower_fiber (c y : ℤ) (n k : ℕ) :
    let u := (consecutivePower c n).1
    let v := (consecutivePower c n).2
    (∃ j : ℕ, j<2^(k+1) ∧ (2:ℤ)^(k+1) ∣ u-(consecutivePower c j).1 ∧
      (2:ℤ)^(k+1) ∣ y-(consecutivePower c j).2) ↔
        (2:ℤ) ∣ c*(y-v) ∧ (2:ℤ)^(k+1) ∣ c*(c+1)*(y^2-v^2) := by
  intro u v
  rw [consecutive_dyadic_orbit]
  have norm : u*(u+1)=c*(c+1)*v^2 := consecutive_product_norm c n
  have par : (2:ℤ) ∣ u-c*v := consecutive_branch_parity c n
  rw [norm,show c*(c+1)*v^2-c*(c+1)*y^2 = -(c*(c+1)*(y^2-v^2)) by ring, dvd_neg]
  have eq : c*(y-v)=(u-c*v)-(u-c*y) := by ring
  rw [eq]
  constructor
  · rintro ⟨h,d⟩; exact ⟨dvd_sub par h,d⟩
  · rintro ⟨h,d⟩; exact ⟨by convert dvd_sub par h using 1 <;> ring,d⟩

theorem dyadic_square_descent (M T y : ℤ) (e : ℕ) :
    4^e*M ∣ y^2-4^e*T ↔ ∃ z : ℤ, y=2^e*z ∧ M ∣ z^2-T := by
  induction e generalizing y with
  | zero => simp
  | succ e ih =>
    constructor
    · rintro ⟨h,hh⟩
      rw [pow_succ (4:ℤ)] at hh
      rcases Int.even_or_odd y with ⟨w,hw⟩ | ⟨w,hw⟩
      · have div : 4^e*M ∣ w^2-4^e*T := ⟨h,by rw [hw] at hh; ring_nf at hh ⊢; omega⟩
        obtain ⟨z,hz,d⟩ := (ih w).mp div
        exact ⟨z,by rw [hw,hz,pow_succ]; ring,d⟩
      · rw [hw] at hh; ring_nf at hh; omega
    · rintro ⟨z,hy,hz⟩
      obtain ⟨h,hh⟩ := (ih (2^e*z)).mpr ⟨z,rfl,hz⟩
      exact ⟨h,by rw [hy,pow_succ,pow_succ (4:ℤ)]; linear_combination 4*hh⟩

theorem dyadic_odd_square_fiber (b y : ℤ) (k : ℕ) :
    let R := 2*b+1
    4*(2:ℤ)^k ∣ y^2-R^2 ↔ 2*(2:ℤ)^k ∣ y-R ∨ 2*(2:ℤ)^k ∣ y+R := by
  intro R
  constructor
  · rintro ⟨h,hh⟩
    rcases Int.even_or_odd y with ⟨w,hw⟩ | ⟨w,hw⟩
    · rw [hw] at hh; dsimp [R] at hh; ring_nf at hh; omega
    · have hit : (2:ℤ)^k ∣ w*(w+1)-b*(b+1) :=
        ⟨h,by dsimp [R] at hh; rw [hw] at hh; ring_nf at hh ⊢; omega⟩
      by_cases even : (2:ℤ) ∣ w-b
      · obtain ⟨j,hj⟩ := dyadic_root_separation k w b even hit
        left; exact ⟨j,by dsimp [R]; rw [hw]; linear_combination 2*hj⟩
      · have par : (2:ℤ) ∣ w-(-1-b) := by omega
        have hit' : (2:ℤ)^k ∣ w*(w+1)-(-1-b)*((-1-b)+1) := by convert hit using 1 <;> ring
        obtain ⟨j,hj⟩ := dyadic_root_separation k w (-1-b) par hit'
        right; exact ⟨j,by dsimp [R]; rw [hw]; linear_combination 2*hj⟩
  · rintro (⟨j,hj⟩ | ⟨j,hj⟩)
    · refine ⟨j*(R+2^k*j), ?_⟩
      rw [show y=R+2*2^k*j by linarith]; ring
    · refine ⟨j*(-R+2^k*j), ?_⟩
      rw [show y= -R+2*2^k*j by linarith]; ring

theorem dyadic_square_lift_fiber (A y : ℤ) (k r : ℕ) (ha : 2 ∣ A) (hk : k ≤ 2^r) :
    let R := 2*(quadraticLift A r).1+1
    4*(2:ℤ)^k ∣ y^2-(4*A+1) ↔ 2*(2:ℤ)^k ∣ y-R ∨ 2*(2:ℤ)^k ∣ y+R := by
  intro R
  obtain ⟨hf,_,_⟩ := quadratic_lift_precision A r ha
  obtain ⟨h,hh⟩ := dvd_trans (pow_dvd_pow (2:ℤ) hk) hf
  have delta : 4*(2:ℤ)^k ∣ R^2-(4*A+1) := ⟨h,by dsimp [R]; linear_combination 4*hh⟩
  have fiber : 4*(2:ℤ)^k ∣ y^2-R^2 ↔ 2*(2:ℤ)^k ∣ y-R ∨ 2*(2:ℤ)^k ∣ y+R := dyadic_odd_square_fiber _ _ _
  rw [← fiber]
  constructor
  · intro d; convert dvd_sub d delta using 1 <;> dsimp [R] <;> ring
  · intro d; convert dvd_add d delta using 1 <;> dsimp [R] <;> ring

theorem dyadic_square_zero_fiber (y : ℤ) (e : ℕ) :
    ((4:ℤ)^e ∣ y^2 ↔ (2:ℤ)^e ∣ y) ∧
    ((4:ℤ)^e*2 ∣ y^2 ↔ (2:ℤ)^e*2 ∣ y) := by
  constructor
  · simpa [dvd_iff_exists_eq_mul_right] using dyadic_square_descent 1 0 y e
  · have h := dyadic_square_descent 2 0 y e
    simp only [mul_zero,sub_zero] at h
    rw [h]
    constructor
    · rintro ⟨z,hy,hz⟩
      rcases Int.even_or_odd z with ⟨w,hw⟩|⟨w,hw⟩
      · exact ⟨w,by rw [hy,hw]; ring⟩
      · obtain ⟨j,hj⟩ := hz; rw [hw] at hj; ring_nf at hj; omega
    · rintro ⟨w,hw⟩; exact ⟨2*w,by rw [hw]; ring,2*w^2,by ring⟩

theorem dyadic_odd_square_existence (T : ℤ) (k : ℕ) :
    (∃ w : ℤ, 8*(2:ℤ)^k ∣ (2*w+1)^2-T) ↔ (8:ℤ) ∣ T-1 := by
  constructor
  · rintro ⟨w,j,hh⟩
    rcases Int.even_or_odd w with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact ⟨v*(w+1)-2^k*j,by rw [hv] at hh ⊢; linear_combination -hh⟩
    · exact ⟨w*(v+1)-2^k*j,by rw [hv] at hh ⊢; linear_combination -hh⟩
  · rintro ⟨a,ha⟩
    let e := (quadraticLift (2*a) (k+1)).1
    have h := (quadratic_lift_precision (2*a) (k+1) (dvd_mul_right _ _)).1
    obtain ⟨j,hj⟩ := dvd_trans (pow_dvd_pow (2:ℤ) (k+1).lt_two_pow_self.le) h
    change e*(e+1)-2*a=2^(k+1)*j at hj
    rw [pow_succ] at hj
    exact ⟨e,j, by linear_combination 4*hj-ha⟩

theorem weighted_square_reduction (g M d i X y : ℤ) (inv : M ∣ d*i-1) :
    g*M ∣ g*d*y^2-X ↔ ∃ U : ℤ, X=g*U ∧ M ∣ y^2-i*U := by
  obtain ⟨b,hb⟩ := inv
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨d*y^2-M*h,by linear_combination -hh, i*h-b*y^2, ?_⟩
    linear_combination -y^2*hb
  · rintro ⟨U,rfl,j,hj⟩
    refine ⟨d*j+b*U, ?_⟩
    linear_combination g*d*hj + g*U*hb

theorem consecutive_product_subtract (c : ℤ) (m n : ℕ) :
    let a := consecutivePower c m
    let b := consecutivePower c (m+n)
    (consecutivePower c n).1=b.1+a.1+2*b.1*a.1-2*c*(c+1)*b.2*a.2 ∧
    (consecutivePower c n).2=(2*a.1+1)*b.2-(2*b.1+1)*a.2 := by
  dsimp only
  rw [consecutive_product_add]
  dsimp [consecutiveJoin]
  have h := consecutive_product_norm c m
  constructor
  · linear_combination -2*(2*(consecutivePower c n).1+1)*h
  · linear_combination -4*(consecutivePower c n).2*h

theorem consecutive_reflected_return (c : ℤ) (m n k : ℕ) (ret : (2:ℤ)^k ∣ (m:ℤ)+n) :
    (2:ℤ)^k ∣ (consecutivePower c n).1-(consecutivePower c m).1 ∧
    (2:ℤ)^k ∣ (consecutivePower c n).2+(consecutivePower c m).2 := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := (consecutive_dyadic_return_iff c k (m+n)).mpr (by exact_mod_cast ret)
  obtain ⟨u,v⟩ := consecutive_product_subtract c m n
  rw [hp,hq] at u v
  constructor
  · exact ⟨(1+2*(consecutivePower c m).1)*p-2*c*(c+1)*q*(consecutivePower c m).2,by linear_combination u⟩
  · exact ⟨(2*(consecutivePower c m).1+1)*q-2*p*(consecutivePower c m).2,by linear_combination v⟩

theorem consecutive_multiplier_difference (c : ℤ) (n m k : ℕ) :
    (2:ℤ)^k ∣ (consecutivePower c n).2-(consecutivePower c m).2 ↔ (2:ℤ)^k ∣ (n:ℤ)-m := by
  have forward (a b : ℕ) (le : a ≤ b) : (2:ℤ)^k ∣ (consecutivePower c b).2-(consecutivePower c a).2 ↔
      (2:ℤ)^k ∣ (b:ℤ)-a := by
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
    simpa using consecutive_multiplier_isometry c a h k
  rcases le_total m n with h|h
  · exact forward m n h
  · simpa only [← neg_sub (consecutivePower c m).2 (consecutivePower c n).2, ← neg_sub (m:ℤ) (n:ℤ), dvd_neg] using forward n m h

theorem consecutive_multiplier_reflection (c : ℤ) (n m k : ℕ) :
    (2:ℤ)^k ∣ (consecutivePower c n).2+(consecutivePower c m).2 ↔ (2:ℤ)^k ∣ (n:ℤ)+m := by
  constructor
  · intro hit
    let p := (2^k-1)*m
    have base : (2:ℕ)^k=2^k-1+1 := by have := Nat.two_pow_pos k; omega
    have sum : p+m=2^k*m := by
      dsimp [p]
      conv_rhs => rw [base]
      ring
    have ret : (2:ℤ)^k ∣ (p:ℤ)+m := ⟨m,by exact_mod_cast sum⟩
    have mirror := (consecutive_reflected_return c m p k (by simpa [add_comm] using ret)).2
    have d : (2:ℤ)^k ∣ (consecutivePower c n).2-(consecutivePower c p).2 := by
      convert dvd_sub hit mirror using 1 <;> ring
    have idx := (consecutive_multiplier_difference c n p k).mp d
    convert dvd_add idx ret using 1 <;> ring
  · intro h; exact (consecutive_reflected_return c m n k (by simpa [add_comm] using h)).2

def consecutivePhase (c y : ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let a := consecutivePhase c y k
    if (2:ℤ)^(k+1) ∣ y-(consecutivePower c a).2 then a else a+2^k

theorem consecutive_phase_decode (c y : ℤ) (k : ℕ) :
    consecutivePhase c y k < 2^k ∧ (2:ℤ)^k ∣ y-(consecutivePower c (consecutivePhase c y k)).2 := by
  induction k with
  | zero => simp [consecutivePhase]
  | succ k ih =>
    let a := consecutivePhase c y k
    obtain ⟨ha,⟨q,hq⟩⟩ := ih
    change a < _ at ha
    change y-(consecutivePower c a).2=_ at hq
    simp only [consecutivePhase]
    change (if _ then a else a+2^k) < _ ∧ _
    split_ifs with good
    · exact ⟨by dsimp [a] at ha ⊢; rw [pow_succ]; omega,good⟩
    · obtain ⟨z,hz⟩ := (show ∃ z:ℤ, (consecutivePower c (a+2^k)).2-(consecutivePower c a).2=2^k*(2*z+1) by
        simpa using consecutive_multiplier_shift c a k 0)
      have odd : ¬ 2 ∣ q := by
        rintro ⟨j,hj⟩; apply good; exact ⟨j,by rw [hq,hj,pow_succ]; ring⟩
      have eq : q=2*(q/2)+1 := by omega
      refine ⟨by simpa only [pow_succ, Nat.mul_two] using Nat.add_lt_add_right ha (2^k), q/2-z, ?_⟩
      rw [pow_succ]; linear_combination hq-hz+(2:ℤ)^k*eq

theorem consecutive_signed_phase_class (c y : ℤ) (n k : ℕ) :
    let a := consecutivePhase c y k
    ((2:ℤ)^k ∣ (consecutivePower c n).2-y ↔ (2:ℤ)^k ∣ (n:ℤ)-a) ∧
    ((2:ℤ)^k ∣ (consecutivePower c n).2+y ↔ (2:ℤ)^k ∣ (n:ℤ)+a) := by
  intro a
  have d : (2:ℤ)^k ∣ y-(consecutivePower c a).2 := (consecutive_phase_decode c y k).2
  rw [← consecutive_multiplier_difference c n a k, ← consecutive_multiplier_reflection c n a k]
  constructor <;> constructor <;> intro h
  · convert dvd_add h d using 1 <;> ring
  · convert dvd_sub h d using 1 <;> ring
  · convert dvd_sub h d using 1 <;> ring
  · convert dvd_add h d using 1 <;> ring

theorem residue_pair_first_hit (S t a b : ℤ) (hs : 0 < S) :
    let f := t+min ((a-t)%S) ((b-t)%S)
    t ≤ f ∧ (S ∣ f-a ∨ S ∣ f-b) ∧
      ∀ j : ℤ, t ≤ j → (S ∣ j-a ∨ S ∣ j-b) → f ≤ j := by
  intro f
  have hit (x : ℤ) : S ∣ t+(x-t)%S-x := by
    convert (Int.dvd_emod_sub_self (x := x-t) (m := S)) using 1 <;> ring
  have lower (x j : ℤ) (hj : t ≤ j) (hd : S ∣ j-x) : (x-t)%S ≤ j-t := by
    have eq : (x-t)%S=(j-t)%S := Int.modEq_iff_dvd.mpr (by convert hd using 1 <;> ring)
    rw [eq]
    have nn := mul_nonneg hs.le (Int.ediv_nonneg (sub_nonneg.mpr hj) hs.le)
    linarith [Int.emod_add_mul_ediv (j-t) S]
  refine ⟨by dsimp [f]; have := Int.emod_nonneg (a-t) hs.ne'; have := Int.emod_nonneg (b-t) hs.ne'; omega, ?_, ?_⟩
  · by_cases h : (a-t)%S ≤ (b-t)%S
    · left; simpa [f,min_eq_left h] using hit a
    · right; simpa [f,min_eq_right (le_of_not_ge h)] using hit b
  · intro j hj h
    rcases h with h|h
    · have := lower a j hj h; dsimp [f]; omega
    · have := lower b j hj h; dsimp [f]; omega

def lowerWindow (c M : ℤ) (m h : ℕ) : Prop :=
  M ∣ (consecutivePower c (m+h)).1-(consecutivePower c m).1 ∧
  M ∣ (consecutivePower c (m+h+1)).1-(consecutivePower c (m+1)).1

theorem consecutive_lower_recurrence (c : ℤ) (n : ℕ) :
    (consecutivePower c (n+2)).1+(consecutivePower c n).1 =
    2*(2*c+1)*(consecutivePower c (n+1)).1+2*c := by
  cases eq : consecutivePower c n with
  | mk u v => simp [consecutivePower,eq]; ring

theorem consecutive_lower_window_shift (c M : ℤ) (m h : ℕ) :
    lowerWindow c M m h ↔ lowerWindow c M 0 h := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    let d (j : ℕ) := (consecutivePower c (j+h)).1-(consecutivePower c j).1
    have eq : d (m+2)=2*(2*c+1)*d (m+1)-d m := by
      dsimp [d]
      rw [show m+2+h=m+h+2 by omega,show m+1+h=m+h+1 by omega]
      linear_combination consecutive_lower_recurrence c (m+h)-consecutive_lower_recurrence c m
    have shift : (M ∣ d (m+1) ∧ M ∣ d (m+2)) ↔ M ∣ d m ∧ M ∣ d (m+1) := by
      rw [eq]
      constructor
      · rintro ⟨b,g⟩
        exact ⟨by convert dvd_sub (dvd_mul_of_dvd_right b (2*(2*c+1))) g using 1; ring,b⟩
      · rintro ⟨a,b⟩; exact ⟨b,dvd_sub (dvd_mul_of_dvd_right b _) a⟩
    simpa only [lowerWindow,d,Nat.succ_eq_add_one,Nat.add_right_comm m 1 h,
      Nat.add_right_comm m 2 h,Nat.add_assoc] using shift

theorem consecutive_lower_window_origin (c M : ℤ) (h : ℕ) :
    lowerWindow c M 0 h ↔ M ∣ (consecutivePower c h).1 ∧ M ∣ 2*c*(c+1)*(consecutivePower c h).2 := by
  cases eq : consecutivePower c h with
  | mk u v =>
    simp only [lowerWindow, Nat.zero_add,consecutivePower,eq]
    simp only [mul_zero,add_zero,zero_add,sub_zero,add_sub_cancel_right]
    constructor
    · rintro ⟨a,b⟩; exact ⟨a,by convert dvd_sub b (dvd_mul_of_dvd_right a (2*c+1)) using 1; ring⟩
    · rintro ⟨a,b⟩; exact ⟨a,dvd_add (dvd_mul_of_dvd_right a _) b⟩

theorem dyadic_odd_factor_cancel (k : ℕ) (x a : ℤ) :
    (2:ℤ)^k ∣ x*(2*a+1) ↔ (2:ℤ)^k ∣ x := by
  have odd : IsCoprime (2:ℤ) (2*a+1) := ⟨-a,1,by ring⟩
  exact ⟨odd.pow_left.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem consecutive_weighted_multiplier (c w : ℤ) (k n : ℕ) :
    (2:ℤ)^k ∣ w*(consecutivePower c n).2 ↔ (2:ℤ)^k ∣ w*(n:ℤ) := by
  by_cases hz : n=0
  · simp [hz,consecutivePower]
  obtain ⟨e,_,⟨t,rfl⟩,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hz
  obtain ⟨z,hz⟩ := consecutive_multiplier_twos c e t
  rw [hz]; push_cast
  simp only [← mul_assoc,dyadic_odd_factor_cancel]

theorem consecutive_lower_even_window (c : ℤ) (k s : ℕ) :
    lowerWindow c (2^k) 0 (2*s) ↔ (2:ℤ)^k ∣ 4*c*(c+1)*(s:ℤ) := by
  rw [consecutive_lower_window_origin,show 2*s=s+s by omega]
  let u := (consecutivePower c s).1
  let v := (consecutivePower c s).2
  have ⟨hu,hv⟩ := consecutive_doubled_coords c s
  have norm := consecutive_product_norm c s
  have lo : (consecutivePower c (s+s)).1=(4*c*(c+1)*v)*v := by dsimp [v]; linear_combination hu+4*norm
  have hi : 2*c*(c+1)*(consecutivePower c (s+s)).2=(4*c*(c+1)*v)*(2*u+1) := by dsimp [u,v]; linear_combination 2*c*(c+1)*hv
  rw [lo,hi,dyadic_odd_factor_cancel,← consecutive_weighted_multiplier c (4*c*(c+1)) k s]
  exact ⟨And.right,fun h => ⟨dvd_mul_of_dvd_left h _,h⟩⟩

theorem consecutive_lower_window_period (c : ℤ) (k m h : ℕ) :
    lowerWindow c (2^k) m h ↔ (2:ℤ)^k ∣ c ∨ ((2:ℤ) ∣ (h:ℤ) ∧ (2:ℤ)^k ∣ 2*c*(c+1)*(h:ℤ)) := by
  rw [consecutive_lower_window_shift]
  rcases Nat.even_or_odd h with ⟨s,hs⟩ | ⟨s,hs⟩
  · rw [show h=2*s by omega,consecutive_lower_even_window]
    push_cast
    have dc : (2:ℤ)^k ∣ 4*c*(c+1)*s ↔ (2:ℤ)^k ∣ 2*c*(c+1)*(2*s) := by
      rw [show 4*c*(c+1)*(s:ℤ)=2*c*(c+1)*(2*s) by ring]
    rw [dc]
    constructor
    · intro hg; exact Or.inr ⟨⟨s,rfl⟩,hg⟩
    · rintro (⟨z,hz⟩|⟨_,d⟩)
      · exact ⟨2*z*(c+1)*(2*s),by linear_combination 2*(c+1)*(2*(s:ℤ))*hz⟩
      · exact d
  · rw [hs,consecutive_lower_window_origin]
    obtain ⟨a,_,hu,_⟩ := consecutive_odd_dyadic_factors c s
    rw [hu,show c*(2*a+1)^2=c*(2*a+1)*(2*a+1) by ring,dyadic_odd_factor_cancel,dyadic_odd_factor_cancel]
    push_cast
    constructor
    · exact fun h => Or.inl h.1
    · rintro (d|⟨bad,_⟩)
      · obtain ⟨z,hz⟩ := d
        exact ⟨⟨z,hz⟩,⟨2*z*(c+1)*(consecutivePower c (2*s+1)).2,by linear_combination 2*(c+1)*(consecutivePower c (2*s+1)).2*hz⟩⟩
      · omega

theorem consecutive_scaled_divisor (N w s : ℤ) (pos : 0 < N) :
    0 < N / (Int.gcd N w : ℤ) ∧
      (N ∣ w*s ↔ N / (Int.gcd N w : ℤ) ∣ s) := by
  let g : ℤ := Int.gcd N w
  have hg : 0 < g := by dsimp [g]; exact_mod_cast Int.gcd_pos_of_ne_zero_left w (ne_of_gt pos)
  have factor : g*(N/g)=N := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left N w)
  change 0 < N/g ∧ (N ∣ w*s ↔ N/g ∣ s)
  constructor
  · by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hg.le hn
    omega
  · rw [← Int.dvd_gcd_mul_iff_dvd_mul]
    change N ∣ g*s ↔ N/g ∣ s
    conv_lhs => lhs; rw [← factor]
    exact mul_dvd_mul_iff_left (ne_of_gt hg)

def lowerTracePeriod (c : ℤ) (k : ℕ) : ℤ :=
  let N := (2:ℤ)^k
  if N ∣ c then 1 else 2*(N / (Int.gcd N (4*c*(c+1)) : ℤ))

theorem consecutive_lower_window_exact_period (c : ℤ) (k m h : ℕ) :
    lowerWindow c (2^k) m h ↔ lowerTracePeriod c k ∣ (h:ℤ) := by
  rw [consecutive_lower_window_period]
  by_cases hc : (2:ℤ)^k ∣ c
  · simp [lowerTracePeriod,hc]
  simp only [lowerTracePeriod,hc,ite_false,false_or]
  let N := (2:ℤ)^k
  let w := 4*c*(c+1)
  let q := N/(Int.gcd N w : ℤ)
  change (2 ∣ (h:ℤ) ∧ N ∣ 2*c*(c+1)*(h:ℤ)) ↔ 2*q ∣ (h:ℤ)
  have reduce (s : ℤ) : N ∣ 2*c*(c+1)*(2*s) ↔ q ∣ s := by
    rw [show 2*c*(c+1)*(2*s)=w*s by dsimp [w]; ring]
    exact (consecutive_scaled_divisor N w s (by dsimp [N]; positivity)).2
  constructor
  · rintro ⟨⟨s,hs⟩,d⟩
    rw [hs] at d ⊢
    exact mul_dvd_mul_left _ ((reduce s).mp d)
  · rintro ⟨j,hj⟩
    have eq : (h:ℤ)=2*(q*j) := by rw [hj,mul_assoc]
    exact ⟨⟨q*j,eq⟩,eq ▸ (reduce (q*j)).mpr (dvd_mul_right q j)⟩

theorem consecutive_lower_window_least_return (c : ℤ) (k m : ℕ) :
    0 < lowerTracePeriod c k ∧ lowerWindow c (2^k) m (lowerTracePeriod c k).toNat ∧
    ∀ h : ℕ, 0<h → lowerWindow c (2^k) m h → lowerTracePeriod c k ≤ (h:ℤ) := by
  have pos : 0 < lowerTracePeriod c k := by
    dsimp only [lowerTracePeriod]
    split
    · decide
    · have hp := (consecutive_scaled_divisor ((2:ℤ)^k) (4*c*(c+1)) 0 (by positivity)).1
      omega
  refine ⟨pos,?_,?_⟩
  · rw [consecutive_lower_window_exact_period,Int.toNat_of_nonneg pos.le]
  · intro h hh hw
    exact Int.le_of_dvd (by exact_mod_cast hh) ((consecutive_lower_window_exact_period c k m h).mp hw)

theorem consecutive_lower_window_lift (c : ℤ) (k m h : ℕ) :
    (lowerWindow c (2^(k+1)) m h → lowerWindow c (2^k) m h) ∧
    (lowerWindow c (2^k) m h → lowerWindow c (2^(k+1)) m (2*h)) := by
  constructor
  · intro ⟨a,b⟩
    have d : (2:ℤ)^k ∣ 2^(k+1) := ⟨2,pow_succ _ _⟩
    exact ⟨dvd_trans d a,dvd_trans d b⟩
  · rw [consecutive_lower_window_period,consecutive_lower_window_period]
    push_cast
    intro hit
    refine Or.inr ⟨⟨(h:ℤ),rfl⟩,?_⟩
    rw [pow_succ]
    rcases hit with ⟨j,hj⟩ | ⟨_,j,hj⟩
    · exact ⟨2*j*(c+1)*(h:ℤ),by linear_combination 4*(c+1)*(h:ℤ)*hj⟩
    · exact ⟨j,by linear_combination 2*hj⟩

theorem consecutive_lower_period_lift (c : ℤ) (k : ℕ) :
    lowerTracePeriod c (k+1)=lowerTracePeriod c k ∨
    lowerTracePeriod c (k+1)=2*lowerTracePeriod c k := by
  let p := lowerTracePeriod c k
  let q := lowerTracePeriod c (k+1)
  obtain ⟨hp,wp,_⟩ := consecutive_lower_window_least_return c k 0
  obtain ⟨hq,wq,bound⟩ := consecutive_lower_window_least_return c (k+1) 0
  have d := (consecutive_lower_window_exact_period c k 0 q.toNat).mp
    ((consecutive_lower_window_lift c k 0 q.toNat).1 wq)
  have upper := bound (2*p.toNat) (by dsimp [p]; omega)
    ((consecutive_lower_window_lift c k 0 p.toNat).2 wp)
  change p ∣ (q.toNat:ℤ) at d
  change 0<p at hp
  change 0<q at hq
  rw [Int.toNat_of_nonneg hq.le] at d
  change q ≤ ((2*p.toNat:ℕ):ℤ) at upper
  push_cast at upper
  rw [Int.toNat_of_nonneg hp.le] at upper
  obtain ⟨j,hj⟩ := d
  have low : 0<j := by by_contra! hh; have := mul_nonpos_of_nonneg_of_nonpos hp.le hh; omega
  have high : j≤2 := by by_contra! hh; have := mul_lt_mul_of_pos_left hh hp; nlinarith
  change q=p ∨ q=2*p
  rcases (show j=1 ∨ j=2 by omega) with h1|h2
  · left; simpa [h1] using hj
  · right; simpa [h2,mul_comm] using hj

theorem consecutive_lower_period_power (c : ℤ) (k : ℕ) :
    ∃ r : ℕ, lowerTracePeriod c k = 2^r := by
  induction k with
  | zero => exact ⟨0,by simp [lowerTracePeriod]⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    rcases consecutive_lower_period_lift c k with h|h
    · exact ⟨r,h.trans hr⟩
    · exact ⟨r+1,by rw [h,hr,pow_succ,mul_comm]⟩

theorem consecutive_lower_power_return (c : ℤ) (k j : ℕ) :
    lowerTracePeriod c k ∣ (2:ℤ)^(j+1) ↔ (2:ℤ)^k ∣ 4*c*(c+1)*2^j := by
  have h := (consecutive_lower_window_exact_period c k 0 (2*2^j)).symm.trans
    (consecutive_lower_even_window c k (2^j))
  push_cast at h
  simpa only [pow_succ (2:ℤ) j, mul_comm ((2:ℤ)^j) 2] using h

theorem consecutive_lower_period_one (c : ℤ) (k : ℕ) :
    lowerTracePeriod c k=1 ↔ (2:ℤ)^k ∣ c := by
  by_cases h : (2:ℤ)^k ∣ c
  · simp [lowerTracePeriod,h]
  · simp only [lowerTracePeriod,h,ite_false,iff_false]; omega

theorem consecutive_lower_period_two (c : ℤ) (k : ℕ) :
    lowerTracePeriod c k=2 ↔ ¬ (2:ℤ)^k ∣ c ∧ (2:ℤ)^k ∣ 4*c*(c+1) := by
  have d : lowerTracePeriod c k ∣ 2 ↔ (2:ℤ)^k ∣ 4*c*(c+1) := by
    simpa using consecutive_lower_power_return c k 0
  rw [← consecutive_lower_period_one,← d]
  have hp := (consecutive_lower_window_least_return c k 0).1
  constructor
  · rintro h; simp [h]
  · rintro ⟨hn,hd⟩; have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd; omega

theorem consecutive_lower_precision_preimage (c z : ℤ) (e j k : ℕ)
    (factor : 4*c*(c+1)=(2:ℤ)^e*(2*z+1)) :
    lowerTracePeriod c k=(2:ℤ)^(j+2) ↔ k=e+j+1 := by
  obtain ⟨r,hr⟩ := consecutive_lower_period_power c k
  have powers (a b : ℕ) : (2:ℤ)^a ∣ (2:ℤ)^b ↔ a≤b := by
    simpa using dyadic_odd_divisibility a b 0
  have cut (t : ℕ) : r≤t+1 ↔ k≤e+t := by
    rw [← powers,← hr,consecutive_lower_power_return,factor]
    rw [show (2:ℤ)^e*(2*z+1)*2^t=2^(e+t)*(2*z+1) by rw [pow_add]; ring]
    exact dyadic_odd_divisibility k (e+t) z
  have a := cut j
  have b := cut (j+1)
  constructor
  · intro eq
    have same : (2:ℤ)^r=2^(j+2) := hr.symm.trans eq
    have l := (powers r (j+2)).mp (dvd_of_eq same)
    have u := (powers (j+2) r).mp (dvd_of_eq same.symm)
    omega
  · intro hk; rw [hr,show r=j+2 by omega]

theorem consecutive_lower_precision_plateaus (c x z : ℤ) (a e k : ℕ)
    (seed : c=(2:ℤ)^a*(2*x+1)) (weight : 4*c*(c+1)=(2:ℤ)^e*(2*z+1)) :
    (lowerTracePeriod c k=1 ↔ k≤a) ∧ (lowerTracePeriod c k=2 ↔ a<k ∧ k≤e) := by
  rw [consecutive_lower_period_one,consecutive_lower_period_two,weight,seed,
      dyadic_odd_divisibility,dyadic_odd_divisibility]
  omega

theorem consecutive_lower_precision_degenerate (k : ℕ) :
    lowerTracePeriod 0 k=1 ∧ lowerTracePeriod (-1) (k+1)=2 := by
  rw [consecutive_lower_period_one,consecutive_lower_period_two]
  have odd := dyadic_odd_divisibility (k+1) 0 (-1)
  norm_num at odd ⊢
  exact odd

theorem signed_dyadic_factor (w : ℤ) (nw : w≠0) :
    ∃ (e : ℕ) (z : ℤ), w=2^e*(2*z+1) := by
  have n : w.natAbs≠0 := by simpa using nw
  obtain ⟨e,_,⟨t,ht⟩,h⟩ := Nat.exists_eq_two_pow_mul_odd n
  rw [ht] at h
  have f : (w.natAbs:ℤ)=(2:ℤ)^e*(2*(t:ℤ)+1) := by exact_mod_cast h
  rcases Int.natAbs_eq w with pos|neg
  · exact ⟨e,t,pos.trans f⟩
  · exact ⟨e,-(t:ℤ)-1,by linear_combination neg-f⟩

theorem consecutive_lower_period_spectrum (c p : ℤ) (hc : c≠0) (hn : c≠ -1) :
    (∃ k : ℕ, lowerTracePeriod c k=p) ↔ ∃ r : ℕ, p=2^r := by
  constructor
  · rintro ⟨k,rfl⟩; exact consecutive_lower_period_power c k
  · rintro ⟨r,rfl⟩
    obtain ⟨e,z,f⟩ := signed_dyadic_factor (4*c*(c+1)) (mul_ne_zero (mul_ne_zero (by decide) hc) (by omega))
    have four (k : ℕ) : lowerTracePeriod c k=4 ↔ k=e+1 := by
      simpa using consecutive_lower_precision_preimage c z e 0 k f
    cases r with
    | zero => exact ⟨0,by simp [lowerTracePeriod]⟩
    | succ r =>
      cases r with
      | zero =>
        have a := (four (e+1)).mpr rfl
        have b : lowerTracePeriod c e≠4 := fun h => by have := (four e).mp h; omega
        have h := consecutive_lower_period_lift c e
        exact ⟨e,by norm_num; omega⟩
      | succ j => exact ⟨e+j+1,(consecutive_lower_precision_preimage c z e j _ f).mpr rfl⟩

theorem dyadic_neighbor_divides (c : ℤ) (d : ℕ) :
    (2:ℤ)^d ∣ c*(c+1) ↔ (2:ℤ)^d ∣ c ∨ (2:ℤ)^d ∣ c+1 := by
  constructor
  · intro hit
    by_cases ev : (2:ℤ) ∣ c
    · obtain ⟨t,ht⟩ := ev
      left
      apply (dyadic_odd_factor_cancel d c t).mp
      simpa only [← ht] using hit
    · have odd : c=2*(c/2)+1 := by omega
      right
      apply (dyadic_odd_factor_cancel d (c+1) (c/2)).mp
      rwa [← odd,mul_comm]
  · rintro (a|b)
    · exact dvd_mul_of_dvd_left a _
    · exact dvd_mul_of_dvd_right b _

theorem consecutive_lower_parameter_cut (c : ℤ) (d j : ℕ) :
    lowerTracePeriod c (d+j+2) ∣ (2:ℤ)^(j+1) ↔
    (2:ℤ)^d ∣ c ∨ (2:ℤ)^d ∣ c+1 := by
  rw [consecutive_lower_power_return,← dyadic_neighbor_divides]
  have lhs : (2:ℤ)^(d+j+2)=(4*2^j)*2^d := by rw [pow_add,pow_add]; ring
  have rhs : 4*c*(c+1)*(2:ℤ)^j=(4*2^j)*(c*(c+1)) := by ring
  rw [lhs,rhs]
  exact mul_dvd_mul_iff_left (by positivity)

theorem consecutive_lower_parameter_two (c : ℤ) (d : ℕ) :
    lowerTracePeriod c (d+2)=2 ↔ ¬ (2:ℤ)^(d+2) ∣ c ∧
    ((2:ℤ)^d ∣ c ∨ (2:ℤ)^d ∣ c+1) := by
  have cut := consecutive_lower_parameter_cut c d 0
  simp only [Nat.add_zero,pow_one] at cut
  have ret := consecutive_lower_power_return c (d+2) 0
  simp only [pow_zero,mul_one,pow_one] at ret
  rw [consecutive_lower_period_two,← ret,cut]

theorem consecutive_lower_parameter_exact (c : ℤ) (d j : ℕ) :
    lowerTracePeriod c (d+j+3)=(2:ℤ)^(j+2) ↔
    ((2:ℤ)^d ∣ c ∨ (2:ℤ)^d ∣ c+1) ∧
    ¬ ((2:ℤ)^(d+1) ∣ c ∨ (2:ℤ)^(d+1) ∣ c+1) := by
  let k := d+j+3
  obtain ⟨r,hr⟩ := consecutive_lower_period_power c k
  have powers (a b : ℕ) : (2:ℤ)^a ∣ (2:ℤ)^b ↔ a≤b := by
    simpa using dyadic_odd_divisibility a b 0
  have hi := consecutive_lower_parameter_cut c d (j+1)
  have lo := consecutive_lower_parameter_cut c (d+1) j
  rw [show d+(j+1)+2=k by dsimp [k]; omega,hr,powers] at hi
  rw [show d+1+j+2=k by dsimp [k]; omega,hr,powers] at lo
  change lowerTracePeriod c k=_ ↔ _
  rw [hr]
  constructor
  · intro eq
    have l := (powers r (j+2)).mp (dvd_of_eq eq)
    have u := (powers (j+2) r).mp (dvd_of_eq eq.symm)
    omega
  · intro h; rw [show r=j+2 by omega]

theorem consecutive_lower_parameter_cap (c : ℤ) (j : ℕ) :
    lowerTracePeriod c (j+3) ∣ (2:ℤ)^(j+1) := by
  have cut := consecutive_lower_parameter_cut c 1 j
  rw [show 1+j+2=j+3 by omega,pow_one] at cut
  exact cut.mpr (by omega)

theorem dyadic_half_class (x : ℤ) (d : ℕ) :
    ((2:ℤ)^d ∣ x ∧ ¬ (2:ℤ)^(d+1) ∣ x) ↔ ∃ i : ℤ, x=2^d*(2*i+1) := by
  constructor
  · rintro ⟨⟨v,hv⟩,hn⟩
    have nd : ¬ (2:ℤ) ∣ v := by
      rintro ⟨i,hi⟩; apply hn; exact ⟨i,by rw [hv,hi,pow_succ,mul_assoc]⟩
    exact ⟨v/2,by rw [← show v=2*(v/2)+1 by omega]; exact hv⟩
  · rintro ⟨i,rfl⟩
    exact ⟨dvd_mul_right _ _,fun h => by have := (dyadic_odd_divisibility (d+1) d i).mp h; omega⟩

theorem consecutive_lower_parameter_blocks (c : ℤ) (t j : ℕ) :
    lowerTracePeriod c (t+j+4)=(2:ℤ)^(j+2) ↔
    (∃ i : ℤ, c=2^(t+1)*(2*i+1)) ∨ (∃ i : ℤ, c+1=2^(t+1)*(2*i+1)) := by
  rw [show t+j+4=(t+1)+j+3 by omega,consecutive_lower_parameter_exact,
    ← dyadic_half_class,← dyadic_half_class]
  have two : (2:ℤ) ∣ 2^(t+1) := ⟨2^t,by rw [pow_succ,mul_comm]⟩
  have excl : ¬ ((2:ℤ)^(t+1) ∣ c ∧ (2:ℤ)^(t+1) ∣ c+1) := by
    rintro ⟨u,v⟩; have := dvd_trans two u; have := dvd_trans two v; omega
  have step : (2:ℤ)^(t+1) ∣ 2^(t+1+1) := ⟨2,pow_succ _ _⟩
  have u := @dvd_trans ℤ _ _ _ c step
  have v := @dvd_trans ℤ _ _ _ (c+1) step
  tauto

theorem adjacent_block_index (H i b q : ℤ) (hp : 0 < H) (bit : b=0 ∨ b=1) :
    (H*(2*i+1)-b)/(2*H)=i ∧
    (0 ≤ H*(2*i+1)-b ∧ H*(2*i+1)-b < 2*H*q ↔ 0 ≤ i ∧ i < q) := by
  have hb : 0 ≤ b ∧ b ≤ 1 := by omega
  have cut (v : ℤ) : 2*H*v ≤ H*(2*i+1)-b ↔ v ≤ i := by
    constructor
    · intro h; by_contra! hv; nlinarith [mul_nonneg hp.le (show 0 ≤ v-i-1 by omega)]
    · intro hv; nlinarith [mul_nonneg hp.le (show 0 ≤ i-v by omega)]
  have eq : H*(2*i+1)-b=(H-b)+(2*H)*i := by ring
  constructor
  · rw [eq,Int.add_mul_ediv_left _ _ (by positivity : 2*H≠0),
      Int.ediv_eq_zero_of_lt (by omega : 0 ≤ H-b) (by omega : H-b < 2*H),zero_add]
  · have low := cut 0
    simp only [mul_zero] at low
    have high := cut q
    omega

theorem consecutive_lower_parameter_enumeration (c : ℤ) (t j : ℕ) :
    let H := (2:ℤ)^(t+1)
    let p := (2:ℤ)^(j+2)
    let i := c/(2*H)
    (0 ≤ c ∧ c < (2:ℤ)^(t+j+4) ∧ lowerTracePeriod c (t+j+4)=p) ↔
      0 ≤ i ∧ i < p ∧ (c=H*(2*i+1) ∨ c+1=H*(2*i+1)) := by
  dsimp only
  let H := (2:ℤ)^(t+1)
  let p := (2:ℤ)^(j+2)
  have hp : 0 < H := by dsimp [H]; positivity
  have size : (2:ℤ)^(t+j+4)=2*H*p := by
    dsimp [H,p]; rw [show t+j+4=1+(t+1)+(j+2) by omega,pow_add,pow_add]; ring
  rw [size,consecutive_lower_parameter_blocks]
  change (0 ≤ c ∧ c < 2*H*p ∧ ((∃ n : ℤ, c=H*(2*n+1)) ∨ ∃ n : ℤ, c+1=H*(2*n+1))) ↔ _
  have decode (n b : ℤ) (bit : b=0 ∨ b=1) (eq : c=H*(2*n+1)-b) :
      c/(2*H)=n ∧ (0 ≤ c ∧ c < 2*H*p ↔ 0 ≤ n ∧ n < p) := by
    rw [eq]; exact adjacent_block_index H n b p hp bit
  change _ ↔ 0 ≤ c/(2*H) ∧ c/(2*H) < p ∧ (c=H*(2*(c/(2*H))+1) ∨ c+1=H*(2*(c/(2*H))+1))
  constructor
  · rintro ⟨a,b,⟨n,h⟩|⟨n,h⟩⟩
    · obtain ⟨idx,bounds⟩ := decode n 0 (Or.inl rfl) (by omega)
      rw [idx]; exact ⟨(bounds.mp ⟨a,b⟩).1,(bounds.mp ⟨a,b⟩).2,Or.inl h⟩
    · obtain ⟨idx,bounds⟩ := decode n 1 (Or.inr rfl) (by omega)
      rw [idx]; exact ⟨(bounds.mp ⟨a,b⟩).1,(bounds.mp ⟨a,b⟩).2,Or.inr h⟩
  · rintro ⟨a,b,h|h⟩
    · obtain ⟨lo,hi⟩ := (decode _ 0 (Or.inl rfl) (by simpa only [sub_zero] using h)).2.mpr ⟨a,b⟩
      exact ⟨lo,hi,Or.inl ⟨_,h⟩⟩
    · have eq : c=H*(2*(c/(2*H))+1)-1 := by omega
      obtain ⟨lo,hi⟩ := (decode _ 1 (Or.inr rfl) eq).2.mpr ⟨a,b⟩
      exact ⟨lo,hi,Or.inr ⟨_,h⟩⟩

end PellLab
