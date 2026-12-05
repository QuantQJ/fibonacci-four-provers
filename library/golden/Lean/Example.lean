import Mathlib

namespace GoldenPairs

/-- Coordinates of a + bφ in the basis (1, φ), where φ² = φ + 1. -/
abbrev Pair := ℤ × ℤ
def mul (x y : Pair) : Pair :=
  (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1 + x.2*y.2)
def conj (x : Pair) : Pair := (x.1+x.2, -x.2)
def norm (x : Pair) : ℤ := x.1^2 + x.1*x.2 - x.2^2
def trace (x : Pair) : ℤ := 2*x.1 + x.2
def power (x : Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => mul (power x n) x

theorem mul_one (x : Pair) : mul x (1,0) = x := by simp [mul]
theorem mul_comm (x y : Pair) : mul x y = mul y x := by
  ext <;> simp [mul] <;> ring
theorem mul_assoc (x y z : Pair) : mul (mul x y) z = mul x (mul y z) := by
  ext <;> simp [mul] <;> ring
theorem conj_involution (x : Pair) : conj (conj x) = x := by simp [conj]
theorem conj_product (x y : Pair) : conj (mul x y) = mul (conj x) (conj y) := by
  ext <;> simp [conj, mul] <;> ring
theorem norm_conjugate (x : Pair) : mul x (conj x) = (norm x,0) := by
  ext <;> simp [norm, conj, mul] <;> ring
theorem norm_product (x y : Pair) : norm (mul x y) = norm x * norm y := by
  unfold mul norm
  dsimp
  ring
theorem discriminant (x : Pair) : trace x^2 - 4*norm x = 5*x.2^2 := by
  unfold trace norm
  ring
theorem trace_square (x : Pair) : trace (mul x x) = trace x^2 - 2*norm x := by
  simp [trace, norm, mul]
  ring
theorem trace_cube (x : Pair) :
    trace (mul (mul x x) x) = trace x^3 - 3*norm x*trace x := by
  simp [trace, norm, mul]
  ring

theorem power_add (x : Pair) (m n : ℕ) : power x (m+n) = mul (power x m) (power x n) := by
  induction n with
  | zero => simp [power, mul_one]
  | succ n ih => rw [← Nat.add_assoc, power, ih, mul_assoc, ← power]
theorem power_double (x : Pair) (n : ℕ) : power x (2*n) = mul (power x n) (power x n) := by
  simpa [two_mul] using power_add x n n
theorem power_odd (x : Pair) (n : ℕ) :
    power x (2*n+1) = mul (mul (power x n) (power x n)) x := by
  rw [power, power_double]
theorem norm_power (x : Pair) (n : ℕ) : norm (power x n) = norm x ^ n := by
  induction n with
  | zero => norm_num [power, norm]
  | succ n ih => rw [power, norm_product, ih, pow_succ]
theorem phi_power (n : ℕ) :
    power (0,1) (n+1) = ((Nat.fib n : ℤ), (Nat.fib (n+1) : ℤ)) := by
  induction n with
  | zero => norm_num [power, mul]
  | succ n ih =>
    rw [power, ih, Nat.fib_add_two]
    simp [mul]

/-- Binary digits are stored least significant first. -/
def digitValue : List Bool → ℕ
  | [] => 0
  | b :: bs => if b then 2 * digitValue bs + 1 else 2 * digitValue bs

theorem digit_value_bound (bs : List Bool) : digitValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [digitValue, pow_succ] <;> omega

theorem decode_bits (n : ℕ) : digitValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b <;> simp [digitValue, Nat.bit, ih]

theorem binary_width (n : ℕ) (positive : 0 < n) :
    2 ^ n.bits.length ≤ 2*n ∧ n < 2 ^ n.bits.length := by
  refine ⟨?_, by simpa only [decode_bits] using digit_value_bound n.bits⟩
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h, List.length_cons, pow_succ]
    by_cases z : n = 0
    · subst n
      have hb := h rfl
      subst b
      decide
    · specialize ih (Nat.pos_of_ne_zero z)
      cases b <;> simp [Nat.bit] <;> omega

/-- One squaring per binary digit and one extra multiplication for each set bit. -/
def binaryPower (x : Pair) : List Bool → Pair
  | [] => (1,0)
  | b :: bs =>
    let half := binaryPower x bs
    let square := mul half half
    if b then mul square x else square

theorem binary_power_correct (x : Pair) (bs : List Bool) :
    binaryPower x bs = power x (digitValue bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [binaryPower, digitValue, ih, power_double, power_odd]

def fastPower (x : Pair) (n : ℕ) : Pair := binaryPower x n.bits

theorem fast_power_correct (x : Pair) (n : ℕ) : fastPower x n = power x n := by
  rw [fastPower, binary_power_correct, decode_bits]

def fastFibPair (n : ℕ) : Pair :=
  let z := fastPower (0,1) n
  (z.2, z.1 + z.2)

theorem fast_fib_pair_correct (n : ℕ) :
    fastFibPair n = ((Nat.fib n : ℤ), (Nat.fib (n+1) : ℤ)) := by
  simpa [fastFibPair, fast_power_correct, power, mul] using phi_power n

theorem fib_hundred :
    ((Nat.fib 100 : ℤ), (Nat.fib 101 : ℤ)) = (354224848179261915075, 573147844013817084101) := by
  rw [← fast_fib_pair_correct 100]
  decide

theorem phi_coefficient (n : ℕ) : (power (0,1) n).2 = (Nat.fib n : ℤ) := by
  cases n with
  | zero => rfl
  | succ n => rw [phi_power]

theorem phi_norm_sign (n : ℕ) : norm (power (0,1) n) = (-1:ℤ)^n := by
  rw [norm_power]; norm_num [norm]

theorem phi_trace_identity (n : ℕ) :
    trace (power (0,1) n)^2 - 5*(Nat.fib n : ℤ)^2 = 4*(-1:ℤ)^n := by
  have h := discriminant (power (0,1) n)
  rw [phi_norm_sign, phi_coefficient] at h
  linarith

private theorem signs (n : ℕ) : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1 := by
  induction n with
  | zero => simp
  | succ n ih => rcases ih with h | h <;> simp [pow_succ, h]

theorem phi_coordinates (n : ℕ) :
    0 ≤ (power (0,1) n).1 ∧ 0 ≤ (power (0,1) n).2 ∧ 0 < (power (0,1) n).1 + (power (0,1) n).2 := by
  induction n with
  | zero => decide
  | succ n ih => simp [power, mul]; omega

def height (z : Pair) : ℤ := z.1+2*z.2

theorem phi_height_strict : StrictMono (fun n => height (power (0,1) n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (phi_coordinates n).2.2
  simp [height, power, mul]; omega

theorem golden_descent (a b : ℤ) (ha : 0≤a) (hb : 0<b)
    (unit : norm (a,b)=1 ∨ norm (a,b)= -1) :
    0≤b-a ∧ height (b-a,a) < height (a,b) ∧ norm (b-a,a) = -norm (a,b) ∧
    mul (b-a,a) (0,1) = (a,b) := by
  have le : a≤b := by
    by_contra! bad
    have gap := mul_pos (by omega : 0<a-b) (by omega : 0<a+b)
    have prod := mul_pos (by omega : 0<a) hb
    rcases unit with h | h <;> simp only [norm] at h <;> nlinarith
  refine ⟨by omega, by simp [height]; omega, ?_, ?_⟩
  · simp [norm]; ring
  · simp [mul]

private theorem reach_unit (k : ℕ) : ∀ a b : ℤ, 0≤a → 0≤b → (height (a,b)).toNat=k →
    (norm (a,b)=1 ∨ norm (a,b)= -1) → ∃ n, power (0,1) n=(a,b) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b ha hb hk unit
    by_cases zero : b=0
    · subst b
      obtain h | h := unit
      · simp [norm] at h
        have one : a=1 := by omega
        exact ⟨0, by simp [power, one]⟩
      · simp [norm] at h
        nlinarith [sq_nonneg a]
    · obtain ⟨nonneg,lt,flip,back⟩ := golden_descent a b ha (by omega) unit
      have lower : 0 ≤ height (b-a,a) := by simp [height]; omega
      have smaller : (height (b-a,a)).toNat < k := by omega
      obtain ⟨n,hn⟩ := ih _ smaller _ _ nonneg ha rfl (by omega)
      exact ⟨n+1, by rw [power, hn, back]⟩

theorem golden_units (a b : ℤ) :
    (0≤a ∧ 0≤b ∧ (norm (a,b)=1 ∨ norm (a,b)= -1)) ↔ ∃! n, power (0,1) n=(a,b) := by
  constructor
  · rintro ⟨ha,hb,h⟩
    obtain ⟨n,hn⟩ := reach_unit _ a b ha hb rfl h
    exact ⟨n, hn, fun k hk => phi_height_strict.injective (congrArg height (hk.trans hn.symm))⟩
  · rintro ⟨n,hn,_⟩
    have pos := phi_coordinates n
    have h := phi_norm_sign n
    rw [hn] at pos h
    exact ⟨pos.1, pos.2.1, by rw [h]; exact signs n⟩

private theorem square_parity (z : ℤ) : z^2 % 2 = z % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> rw [h] <;> decide

theorem trace_lift (x y : ℤ) (_hx : 0≤x) (hy : 0≤y)
    (h : y^2-5*x^2=4 ∨ y^2-5*x^2= -4) :
    ∃ a : ℤ, 0≤a ∧ y=2*a+x ∧ (norm (a,x)=1 ∨ norm (a,x)= -1) := by
  have same : y%2=x%2 := by
    rw [← square_parity y, ← square_parity x]
    omega
  have le : x ≤ y := by
    by_contra! bad
    have gap := mul_pos (by omega : 0<x-y) (by omega : 0<x+y)
    rcases h with h | h <;> nlinarith [sq_nonneg (x-1)]
  let a := (y-x)/2
  have eq : y=2*a+x := by dsimp [a]; omega
  refine ⟨a, by omega, eq, ?_⟩
  have disc := discriminant (a,x)
  simp only [trace] at disc
  rw [← eq] at disc
  omega

theorem square_witness_classification (x y : ℤ) (hx : 0≤x) (hy : 0≤y) :
    (y^2-5*x^2=4 ∨ y^2-5*x^2= -4) ↔
    ∃ n, (Nat.fib n : ℤ)=x ∧ trace (power (0,1) n)=y := by
  constructor
  · intro h
    obtain ⟨a,ha,eq,unit⟩ := trace_lift x y hx hy h
    obtain ⟨n,hn,_⟩ := (golden_units a x).mp ⟨ha,hx,unit⟩
    exact ⟨n, by rw [← phi_coefficient, hn], by rw [hn, eq]; rfl⟩
  · rintro ⟨n,rfl,rfl⟩
    rw [phi_trace_identity]
    rcases signs n with h | h <;> simp [h]

theorem fibonacci_square_test (x : ℤ) (hx : 0≤x) :
    (∃ n, (Nat.fib n : ℤ)=x) ↔ ∃ y : ℤ, y^2=5*x^2+4 ∨ y^2=5*x^2-4 := by
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨trace (power (0,1) n), ?_⟩
    have eq := phi_trace_identity n
    rcases signs n with h | h <;> rw [h] at eq <;> omega
  · rintro ⟨y,h⟩
    obtain ⟨n,hn,_⟩ := (square_witness_classification x |y| hx (abs_nonneg _)).mp (by rw [sq_abs]; omega)
    exact ⟨n,hn⟩

theorem square_tests_overlap (x : ℤ) (hx : 0≤x) :
    ((∃ u : ℤ, u^2=5*x^2+4) ∧ (∃ v : ℤ, v^2=5*x^2-4)) ↔ x=1 := by
  constructor
  · rintro ⟨⟨u,hu⟩,v,hv⟩
    have U := sq_abs u
    have V := sq_abs v
    by_contra ne
    have two : 2≤x := by
      by_contra! bad
      have zero : x=0 := by omega
      subst x; nlinarith [sq_nonneg v]
    have four : 4≤|v| := by
      by_contra! bad
      nlinarith [sq_nonneg (x-2), mul_nonneg (by omega : 0≤3-|v|) (by positivity : 0≤3+|v|)]
    have lt : |v| < |u| := by
      by_contra! bad
      nlinarith [mul_nonneg (by omega : 0≤|v|-|u|) (by positivity : 0≤|v|+|u|)]
    nlinarith [mul_nonneg (by omega : 0≤|u|-|v|-1) (by positivity : 0≤|u|+|v|+1)]
  · rintro rfl
    exact ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩

def squareCheck (z : ℤ) : Bool := decide (Int.sqrt z * Int.sqrt z = z)

theorem square_check_spec (z : ℤ) : squareCheck z = true ↔ ∃ y : ℤ, y^2=z := by
  simpa only [squareCheck, decide_eq_true_eq, pow_two] using (Int.exists_mul_self z).symm

def fibonacciCheck (x : ℤ) : Bool :=
  decide (0≤x) && (squareCheck (5*x^2+4) || squareCheck (5*x^2-4))

theorem fibonacci_check_spec (x : ℤ) : fibonacciCheck x = true ↔ ∃ n, (Nat.fib n : ℤ)=x := by
  simp only [fibonacciCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, square_check_spec]
  constructor
  · rintro ⟨hx, test⟩
    apply (fibonacci_square_test x hx).mpr
    rcases test with ⟨u,hu⟩ | ⟨v,hv⟩
    · exact ⟨u,Or.inl hu⟩
    · exact ⟨v,Or.inr hv⟩
  · rintro ⟨n,rfl⟩
    have hx : (0:ℤ) ≤ Nat.fib n := by positivity
    obtain ⟨y,hy | hy⟩ := (fibonacci_square_test _ hx).mp ⟨n,rfl⟩
    · exact ⟨hx, Or.inl ⟨y,hy⟩⟩
    · exact ⟨hx, Or.inr ⟨y,hy⟩⟩

theorem square_check_example : fibonacciCheck 144 = true ∧ fibonacciCheck 145 = false := by
  norm_num [fibonacciCheck, squareCheck, Int.sqrt]

def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas n + lucas (n+1)

theorem trace_lucas (n : ℕ) : trace (power (0,1) n) = lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k first second =>
    rw [lucas, ← first, ← second]
    simp only [power, trace, mul]
    ring

theorem lucas_fib_classification (x y : ℤ) (hx : 0≤x) (hy : 0≤y) :
    (y^2-5*x^2=4 ∨ y^2-5*x^2= -4) ↔ ∃ n, (Nat.fib n : ℤ)=x ∧ lucas n=y := by
  simpa only [trace_lucas] using square_witness_classification x y hx hy

/-- Candidate for the square of the Fibonacci term accompanying a Lucas value. -/
def companionSquare (y : ℤ) : ℤ :=
  y^2 / 5 + if y^2 % 5 = 1 then 1 else 0

theorem lucas_companion_test (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ n, (Nat.fib n : ℤ) = x ∧ lucas n = y) ↔
    (y^2 % 5 = 1 ∨ y^2 % 5 = 4) ∧ x^2 = companionSquare y := by
  rw [← lucas_fib_classification x y hx hy]
  unfold companionSquare
  split <;> omega

theorem lucas_companion_unique (m n : ℕ) (same : lucas m = lucas n) : Nat.fib m = Nat.fib n := by
  have nonneg (j : ℕ) : 0 ≤ lucas j := by
    rw [← trace_lucas, trace]
    obtain ⟨ha,hb,_⟩ := phi_coordinates j
    omega
  have atIndex (j : ℕ) := ((lucas_companion_test (Nat.fib j) (lucas j) (by positivity) (nonneg j)).1
    ⟨j,rfl,rfl⟩).2
  have sq := atIndex m
  rw [same, ← atIndex n] at sq
  exact_mod_cast (by nlinarith only [sq, (show (0:ℤ) ≤ Nat.fib m by positivity),
    (show (0:ℤ) ≤ Nat.fib n by positivity)] : (Nat.fib m : ℤ) = Nat.fib n)

theorem lucas_index_unique (m n : ℕ) (same : lucas m = lucas n) : m = n := by
  apply phi_height_strict.injective
  have coord := lucas_companion_unique m n same
  have sndEq : (power (0,1) m).2 = (power (0,1) n).2 := by simp only [phi_coefficient, coord]
  rw [← trace_lucas, ← trace_lucas, trace, trace] at same
  change (power (0,1) m).1 + 2*(power (0,1) m).2 = (power (0,1) n).1 + 2*(power (0,1) n).2
  omega

def lucasCheck (y : ℤ) : Bool :=
  decide (0 ≤ y ∧ (y^2 % 5 = 1 ∨ y^2 % 5 = 4)) && squareCheck (companionSquare y)

theorem lucas_check_spec (y : ℤ) : lucasCheck y = true ↔ ∃ n, lucas n = y := by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, square_check_spec]
  constructor
  · rintro ⟨⟨hy,rem⟩,z,sq⟩
    obtain ⟨n,_,hn⟩ := (lucas_companion_test |z| y (abs_nonneg _) hy).2 ⟨rem,by rwa [sq_abs]⟩
    exact ⟨n,hn⟩
  · rintro ⟨n,rfl⟩
    have hy : 0 ≤ lucas n := by
      rw [← trace_lucas, trace]
      obtain ⟨ha,hb,_⟩ := phi_coordinates n
      omega
    obtain ⟨rem,sq⟩ := (lucas_companion_test (Nat.fib n) (lucas n) (by positivity) hy).1 ⟨n,rfl,rfl⟩
    exact ⟨⟨hy,rem⟩,Nat.fib n,sq⟩

theorem lucas_check_example : lucasCheck 123 = true ∧ companionSquare 123 = 55^2 ∧
    lucasCheck 124 = false := by norm_num [lucasCheck, companionSquare, squareCheck, Int.sqrt]

end GoldenPairs
