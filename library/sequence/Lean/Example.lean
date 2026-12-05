import Mathlib

namespace SequenceIdentities

def Follows (u : ℕ → ℕ) : Prop := ∀ n, u (n+2) = u n + u (n+1)

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas n + lucas (n+1)

def total (f : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range k, f i

variable {u : ℕ → ℕ}

theorem window_sum (h : Follows u) (n k : ℕ) :
    total (fun i => u (n+i)) k + u (n+1) = u (n+k+1) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [total, Finset.sum_range_succ] at *
    change _ = u ((n+k)+2)
    rw [h (n+k)]
    omega

theorem stride_sum (h : Follows u) (n k : ℕ) :
    total (fun i => u (n+2*i+1)) k + u n = u (n+2*k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [total, Finset.sum_range_succ] at *
    rw [show n+2*(k+1) = (n+2*k)+2 by omega, h (n+2*k)]
    omega

theorem square_sum (h : Follows u) (n k : ℕ) :
    total (fun i => u (n+i+1)^2) k + u n * u (n+1) = u (n+k) * u (n+k+1) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [total, Finset.sum_range_succ] at *
    change _ = u (n+k+1) * u (n+k+2)
    rw [h (n+k)]
    nlinarith only [ih]

theorem ten_terms (h : Follows u) (n : ℕ) :
    total (fun i => u (n+i)) 10 = 11*u (n+6) := by
  have endpoint := window_sum h n 10
  have h0 := h n
  have h1 := h (n+1)
  have h2 := h (n+2)
  have h3 := h (n+3)
  have h4 := h (n+4)
  have h5 := h (n+5)
  have h6 := h (n+6)
  have h7 := h (n+7)
  have h8 := h (n+8)
  have h9 := h (n+9)
  norm_num [Nat.add_assoc] at *
  omega

theorem fib_ten (n : ℕ) : total (fun i => Nat.fib (n+i)) 10 = 11*Nat.fib (n+6) :=
  ten_terms (fun _ => Nat.fib_add_two) n

theorem lucas_ten (n : ℕ) : total (fun i => lucas (n+i)) 10 = 11*lucas (n+6) :=
  ten_terms (fun _ => rfl) n

theorem addition (h : Follows u) (n k : ℕ) :
    u (n+k+1) = Nat.fib k * u n + Nat.fib (k+1) * u (n+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h n
  | more k ha hb =>
    simp only [← Nat.add_assoc] at hb
    rw [show n+(k+2)+1 = (n+k+1)+2 by omega, h (n+k+1), ha, hb]
    rw [Nat.fib_add_two (n := k+1), Nat.fib_add_two (n := k)]
    ring

theorem odd_double (n : ℕ) : Nat.fib (n+n+1) = Nat.fib n^2 + Nat.fib (n+1)^2 := by
  simpa [pow_two] using addition (fun _ => Nat.fib_add_two) n n

theorem even_double (n : ℕ) :
    Nat.fib (n+n+2) = Nat.fib (n+1) * (Nat.fib n + Nat.fib (n+2)) := by
  have h := addition (u := Nat.fib) (fun _ => Nat.fib_add_two) (n+1) n
  change Nat.fib (n+n+2) = _
  rw [show n+n+2 = (n+1)+n+1 by omega, h]
  ring

theorem lucas_from_fib (n : ℕ) : lucas (n+1) = 2*Nat.fib n + Nat.fib (n+1) := by
  simpa [lucas, Nat.mul_comm] using addition (u := lucas) (fun _ => rfl) 0 n

theorem gcd_shift (h : Follows u) (n k : ℕ) :
    (u (n+k)).gcd (u (n+k+1)) = (u n).gcd (u (n+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (u (n+k+1)).gcd (u (n+k+2)) = _
    rw [h (n+k), Nat.gcd_add_self_right, Nat.gcd_comm, ih]

theorem common_divisor (h : Follows u) (n k d : ℕ) :
    (d ∣ u (n+k) ∧ d ∣ u (n+k+1)) ↔ (d ∣ u n ∧ d ∣ u (n+1)) := by
  rw [← Nat.dvd_gcd_iff, ← Nat.dvd_gcd_iff, gcd_shift h n k]

theorem fib_coprime (n : ℕ) : (Nat.fib n).gcd (Nat.fib (n+1)) = 1 := by
  simpa using gcd_shift (u := Nat.fib) (fun _ => Nat.fib_add_two) 0 n

theorem lucas_coprime (n : ℕ) : (lucas n).gcd (lucas (n+1)) = 1 := by
  simpa [lucas] using gcd_shift (u := lucas) (fun _ => rfl) 0 n

theorem fib_gcd_add (m n : ℕ) :
    (Nat.fib m).gcd (Nat.fib (n+m)) = (Nat.fib m).gcd (Nat.fib n) :=
  Nat.gcd_fib_add_self m n

theorem fib_gcd (m n : ℕ) :
    (Nat.fib m).gcd (Nat.fib n) = Nat.fib (m.gcd n) := (Nat.fib_gcd m n).symm

theorem fib_gcd_remainder (m n : ℕ) :
    (Nat.fib m).gcd (Nat.fib (n%m)) = (Nat.fib m).gcd (Nat.fib n) := by
  rw [fib_gcd, fib_gcd]
  exact congrArg Nat.fib ((Nat.gcd_comm m (n%m)).trans (Nat.gcd_rec m n).symm)

theorem fib_dvd_of_index (m n : ℕ) (h : m ∣ n) : Nat.fib m ∣ Nat.fib n :=
  Nat.isDvdSequence_fib m n h

theorem fib_shared_divisor (m n d : ℕ) :
    d ∣ Nat.fib (m.gcd n) ↔ d ∣ Nat.fib m ∧ d ∣ Nat.fib n := by
  rw [← fib_gcd, Nat.dvd_gcd_iff]

def FirstZeroIndex (d r : ℕ) : Prop :=
  0 < r ∧ d ∣ Nat.fib r ∧ ∀ k, 0 < k → d ∣ Nat.fib k → r ≤ k

theorem fib_rank_test {d r : ℕ} (first : FirstZeroIndex d r) (n : ℕ) :
    d ∣ Nat.fib n ↔ r ∣ n := by
  obtain ⟨pos, hit, least⟩ := first
  constructor
  · intro hn
    apply Nat.gcd_eq_left_iff_dvd.mp
    apply Nat.le_antisymm (Nat.gcd_le_left n pos)
    exact least _ (Nat.gcd_pos_of_pos_left n pos) ((fib_shared_divisor r n d).2 ⟨hit, hn⟩)
  · exact fun hn => dvd_trans hit (fib_dvd_of_index r n hn)

theorem simultaneous_ranks {a b r s : ℕ} (ra : FirstZeroIndex a r) (rb : FirstZeroIndex b s)
    (n : ℕ) : (a ∣ Nat.fib n ∧ b ∣ Nat.fib n) ↔ r.lcm s ∣ n := by
  rw [fib_rank_test ra, fib_rank_test rb, Nat.lcm_dvd_iff]

theorem fib_index_rank (m : ℕ) (hm : 3 ≤ m) : FirstZeroIndex (Nat.fib m) m := by
  refine ⟨by omega, dvd_refl _, ?_⟩
  intro k pos hit
  by_contra! below
  have small := Nat.le_of_dvd (Nat.fib_pos.mpr pos) hit
  have pred : Nat.fib (m-1) < Nat.fib m := (Nat.fib_lt_fib (by omega : 2 ≤ m-1)).2 (by omega)
  have bound := Nat.fib_mono (show k ≤ m-1 by omega)
  omega

theorem fib_dvd_iff_index (m n : ℕ) (hm : 3 ≤ m) : Nat.fib m ∣ Nat.fib n ↔ m ∣ n :=
  fib_rank_test (fib_index_rank m hm) n

theorem rank_certificate (d r : ℕ) : FirstZeroIndex d r ↔
    0 < r ∧ d ∣ Nat.fib r ∧ ∀ k ∈ Finset.Ico 1 r, ¬d ∣ Nat.fib k := by
  simp only [FirstZeroIndex, Finset.mem_Ico]
  constructor
  · rintro ⟨pos, hit, least⟩
    exact ⟨pos, hit, fun k hk hd => (Nat.not_le_of_lt hk.2) (least k hk.1 hd)⟩
  · rintro ⟨pos, hit, excluded⟩
    refine ⟨pos, hit, ?_⟩
    intro k hk hd
    by_contra! early
    exact excluded k ⟨hk, early⟩ hd

theorem rank_twelve : FirstZeroIndex 12 12 := (rank_certificate 12 12).2 (by decide)
theorem rank_seven : FirstZeroIndex 7 8 := (rank_certificate 7 8).2 (by decide)
theorem seven_and_twelve (n : ℕ) : (7 ∣ Nat.fib n ∧ 12 ∣ Nat.fib n) ↔ 24 ∣ n :=
  simultaneous_ranks rank_seven rank_twelve n

/-- Polarized product sum for two additive sequences with independent offsets. -/
theorem mixed_window_sum {v : ℕ → ℕ} (hu : Follows u) (hv : Follows v) (a b k : ℕ) :
    2*total (fun i => u (a+i+1)*v (b+i+1)) k + u a*v (b+1)+u (a+1)*v b =
      u (a+k)*v (b+k+1)+u (a+k+1)*v (b+k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [total,Finset.sum_range_succ] at *
    change _ = u (a+k+1)*v (b+k+2)+u (a+k+2)*v (b+k+1)
    rw [hu (a+k),hv (b+k)]
    nlinarith only [ih]

/-- The last omitted summand, at i=n, would contain F(0)=0. -/
def response (f : ℕ → ℕ) (n : ℕ) := total (fun i => f i * Nat.fib (n-i)) n

theorem response_step (f : ℕ → ℕ) (n : ℕ) :
    response f (n+2) = response f n + response f (n+1) + f (n+1) := by
  have split : ∀ i ∈ Finset.range (n+1), f i*Nat.fib (n+2-i) =
      f i*Nat.fib (n-i)+f i*Nat.fib (n+1-i) := by
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n+2-i=(n-i)+2 by omega, Nat.fib_add_two, Nat.mul_add,
        show n+1-i=(n-i)+1 by omega]
  unfold response total
  rw [Finset.sum_range_succ (n := n+1), Finset.sum_congr rfl split, Finset.sum_add_distrib,
      Finset.sum_range_succ (n := n) (f := fun i => f i*Nat.fib (n-i))]
  simp

/-- Solve z(n+2)=z(n)+z(n+1)+f(n) with arbitrary initial values. -/
theorem forced_solution (z f : ℕ → ℕ) (step : ∀ n, z (n+2)=z n+z (n+1)+f n) (n : ℕ) :
    z (n+1)=Nat.fib n*z 0+Nat.fib (n+1)*z 1+response f n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [response,total]
  | one => simpa [response,total,Nat.fib_add_two,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using step 0
  | more n a b =>
    rw [step (n+1),a,b,response_step,Nat.fib_add_two (n := n+1),Nat.fib_add_two (n := n)]
    ring

theorem forced_unique (z w f : ℕ → ℕ) (zstep : ∀ n, z (n+2)=z n+z (n+1)+f n)
    (wstep : ∀ n, w (n+2)=w n+w (n+1)+f n) (h0 : z 0=w 0) (h1 : z 1=w 1) (n : ℕ) :
    z n=w n := by
  cases n with
  | zero => exact h0
  | succ n => rw [forced_solution z f zstep,forced_solution w f wstep,h0,h1]

theorem lucas_convolution (n : ℕ) : response lucas n=(n+1)*Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n a b =>
    rw [response_step,a,b,lucas_from_fib,Nat.fib_add_two]
    ring

private theorem lucas_trace (n : ℕ) : lucas n + Nat.fib n=2*Nat.fib (n+1) := by
  cases n with
  | zero => rfl
  | succ n => rw [lucas_from_fib,Nat.fib_add_two]; ring

theorem fib_convolution (n : ℕ) : 5*response Nat.fib n+Nat.fib n=n*lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n a b =>
    have balance : 2*lucas n+lucas (n+1)=5*Nat.fib (n+1) := by
      linarith [lucas_trace n,lucas_from_fib n]
    rw [response_step, Nat.fib_add_two, show lucas (n+2)=lucas n+lucas (n+1) by rfl]
    nlinarith only [a,b,balance]

theorem response_superposition (f g : ℕ → ℕ) (a b n : ℕ) :
    response (fun i => a*f i+b*g i) n=a*response f n+b*response g n := by
  simp [response,total,add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]

theorem impulse_response (m a n : ℕ) :
    response (fun i => if i=m then a else 0) n=a*Nat.fib (n-m) := by
  by_cases h : m<n
  · simp [response,total,ite_mul,Finset.mem_range,h]
  · simp [response,total,ite_mul,Finset.mem_range,h,Nat.sub_eq_zero_of_le (show n ≤ m by omega)]

/-- Replace the Lucas kernel by two adjacent Fibonacci kernels. -/
theorem lucas_kernel (f : ℕ → ℕ) (n : ℕ) :
    total (fun i => f i*lucas (n-i)) (n+1)+response f n=2*response f (n+1) := by
  have point : ∀ i ∈ Finset.range (n+1),
      f i*lucas (n-i)+f i*Nat.fib (n-i)=2*(f i*Nat.fib (n+1-i)) := by
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n+1-i=(n-i)+1 by omega]
    linear_combination f i*lucas_trace (n-i)
  have eq := Finset.sum_congr rfl point
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at eq
  unfold response total
  simpa only [Finset.sum_range_succ (n := n) (f := fun i => f i*Nat.fib (n-i)),
    Nat.sub_self,Nat.fib_zero,mul_zero,add_zero] using eq

theorem lucas_self_convolution (n : ℕ) :
    total (fun i => lucas i*lucas (n-i)) (n+1)+(n+1)*Nat.fib n=2*((n+2)*Nat.fib (n+1)) := by
  simpa only [lucas_convolution] using lucas_kernel lucas n

theorem fib_double_lucas (n : ℕ) : Nat.fib (2*n)=Nat.fib n*lucas n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [show 2*(k+1)=k+k+2 by omega,even_double,lucas_from_fib,Nat.fib_add_two]
    ring

theorem fib_lucas_gcd (n : ℕ) : (Nat.fib n).gcd (lucas n)=(Nat.fib n).gcd 2 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [lucas_from_fib,Nat.gcd_add_self_right]
    exact Nat.Coprime.gcd_mul_right_cancel_right 2 (fib_coprime k)

private theorem lucas_size (n : ℕ) (hn : 2≤n) : Nat.fib n<lucas n ∧ 2<lucas n := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  have pos := Nat.fib_pos.mpr (show 0<j by omega)
  have pos' := Nat.fib_pos.mpr (show 0<j+1 by omega)
  rw [lucas_from_fib]; omega

theorem lucas_index_rank (n : ℕ) (hn : 2≤n) : FirstZeroIndex (lucas n) (2*n) := by
  have hit : lucas n ∣ Nat.fib (2*n) := by rw [fib_double_lucas]; exact dvd_mul_left _ _
  refine ⟨by omega,hit,?_⟩
  intro k pos hk
  by_contra! early
  let g := (2*n).gcd k
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have small : g<2*n := lt_of_le_of_lt (Nat.gcd_le_right _ pos) early
  have half : g≤n := by
    obtain ⟨s,hs⟩ := Nat.gcd_dvd_left (2*n) k
    change 2*n=g*s at hs
    have two : 2 ≤ s := by by_contra! h; interval_cases s <;> omega
    nlinarith [Nat.mul_le_mul_left g two]
  have shared := (fib_shared_divisor (2*n) k (lucas n)).2 ⟨hit,hk⟩
  have le := Nat.le_of_dvd (Nat.fib_pos.mpr hg) shared
  exact (Nat.not_lt_of_ge (le.trans (Nat.fib_mono half))) (lucas_size n hn).1

theorem lucas_dvd_fib_iff (n m : ℕ) (hn : 2≤n) : lucas n ∣ Nat.fib m ↔ 2*n ∣ m :=
  fib_rank_test (lucas_index_rank n hn) m

/-- A Fibonacci zero at r advances any additive sequence's positive-index hits by r. -/
theorem divisor_shift (h : Follows u) (d j r : ℕ) (hr : d ∣ Nat.fib r) (hj : d ∣ u (j+1)) :
    d ∣ u (j+1+r) := by
  rw [show j+1+r=j+r+1 by omega,addition h]
  exact dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_right hj _)

theorem lucas_odd_multiple (n k : ℕ) : lucas n ∣ lucas (n*(2*k+1)) := by
  cases n with
  | zero => simp
  | succ j =>
    induction k with
    | zero => simp
    | succ k ih =>
      have hit : lucas (j+1) ∣ Nat.fib (2*(j+1)) := by rw [fib_double_lucas]; exact dvd_mul_left _ _
      have e : (j+1)*(2*k+1)=(j+1)*(2*k)+j+1 := by ring
      rw [e] at ih
      rw [show (j+1)*(2*(k+1)+1)=((j+1)*(2*k)+j)+1+2*(j+1) by ring]
      exact divisor_shift (u := lucas) (fun _ => rfl) _ _ _ hit ih

theorem lucas_dvd_lucas_iff (n m : ℕ) (hn : 2≤n) :
    lucas n ∣ lucas m ↔ ∃ k, m=n*(2*k+1) := by
  constructor
  · intro hit
    have twice : lucas n ∣ Nat.fib (2*m) := by rw [fib_double_lucas]; exact dvd_mul_of_dvd_right hit _
    obtain ⟨s,hs⟩ := (lucas_dvd_fib_iff n (2*m) hn).1 twice
    have hms : m=n*s := by nlinarith only [hs]
    refine ⟨s/2,?_⟩
    have odd : s%2=1 := by
      by_contra! bad
      have eq : m=(2*n)*(s/2) := by calc
        m=n*s := hms
        _=n*(2*(s/2)) := congrArg (n*·) (by omega)
        _=_ := by ring
      have both := ((lucas_dvd_fib_iff n m hn).2 ⟨s/2,eq⟩)
      have gcdhit := Nat.dvd_gcd both hit
      rw [fib_lucas_gcd] at gcdhit
      have bound := Nat.le_of_dvd (by decide : 0<2) (dvd_trans gcdhit (Nat.gcd_dvd_right _ _))
      exact (Nat.not_lt_of_ge bound) (lucas_size n hn).2
    calc m=n*s := hms
         _=n*(2*(s/2)+1) := congrArg (n*·) (by omega)
  · rintro ⟨k,rfl⟩; exact lucas_odd_multiple n k

theorem two_lucas_hits (a b m : ℕ) (ha : 2≤a) (hb : 2≤b) :
    (lucas a ∣ Nat.fib m ∧ lucas b ∣ Nat.fib m) ↔ (2*a).lcm (2*b) ∣ m :=
  simultaneous_ranks (lucas_index_rank a ha) (lucas_index_rank b hb) m

private theorem fib_even_index (m : ℕ) : 2 ∣ Nat.fib m ↔ 3 ∣ m :=
  fib_rank_test ((rank_certificate 2 3).2 (by decide)) m

theorem lucas_even_iff (m : ℕ) : 2 ∣ lucas m ↔ 3 ∣ m := by
  rw [← fib_even_index]
  cases m with
  | zero => decide
  | succ j => rw [lucas_from_fib]; omega

theorem fib_lucas_gcd_exact (m : ℕ) :
    (Nat.fib m).gcd (lucas m)=if 3 ∣ m then 2 else 1 := by
  rw [fib_lucas_gcd, Nat.gcd_comm, Nat.gcd_rec 2]
  split_ifs with h
  · have parity := (fib_even_index m).2 h
    rw [Nat.mod_eq_zero_of_dvd parity]; rfl
  · have parity : ¬ 2 ∣ Nat.fib m := fun p => h ((fib_even_index m).1 p)
    rw [show Nat.fib m % 2=1 by omega]; rfl

theorem lucas_dvd_fib_all (n m : ℕ) : lucas n ∣ Nat.fib m ↔
    (n=0 ∧ 3 ∣ m) ∨ n=1 ∨ (2≤n ∧ 2*n ∣ m) := by
  match n with
  | 0 => simpa [lucas] using fib_even_index m
  | 1 => simp [lucas]
  | n+2 => simp [lucas_dvd_fib_iff _ _ (by omega : 2≤n+2)]

theorem lucas_dvd_lucas_all (n m : ℕ) : lucas n ∣ lucas m ↔
    (n=0 ∧ 3 ∣ m) ∨ n=1 ∨ (2≤n ∧ ∃ k, m=n*(2*k+1)) := by
  match n with
  | 0 => simpa [lucas] using lucas_even_iff m
  | 1 => simp [lucas]
  | n+2 => simp [lucas_dvd_lucas_iff _ _ (by omega : 2≤n+2)]

private theorem positive_lucas (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j a b => change 0 < lucas j+lucas (j+1); omega

private theorem lucas_strict_after_one (i j : ℕ) (hi : 0 < i) (lt : i < j) : lucas i < lucas j := by
  have mono : StrictMono (fun k => lucas (k+1)) := strictMono_nat_of_lt_succ
    (fun k => by change lucas (k+1) < lucas k+lucas (k+1); have := positive_lucas k; omega)
  simpa [Nat.sub_add_cancel (show 1 ≤ i by omega), Nat.sub_add_cancel (show 1 ≤ j by omega)]
    using mono (show i-1 < j-1 by omega)

private theorem proper_quotient {a b : ℕ} (pos : 0 < a) (lt : a < b) (div : a ∣ b) :
    ∃ q, 2 ≤ q ∧ b=a*q := by
  obtain ⟨q,rfl⟩ := div
  refine ⟨q,?_,rfl⟩
  by_contra! low
  interval_cases q <;> omega

theorem fib_factor_witness (a b : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b) :
    2 ≤ Nat.fib a ∧ ∃ q, 2 ≤ q ∧ Nat.fib (a*b)=Nat.fib a*q := by
  have grow : a < a*b := by nlinarith [Nat.mul_le_mul_left a hb]
  have big : 2 ≤ Nat.fib a := Nat.fib_mono ha
  exact ⟨big, proper_quotient (by omega) ((Nat.fib_lt_fib (by omega)).2 grow)
    (fib_dvd_of_index a (a*b) ⟨b,rfl⟩)⟩

theorem lucas_factor_witness (a k : ℕ) (ha : 2 ≤ a) (hk : 0 < k) :
    2 ≤ lucas a ∧ ∃ q, 2 ≤ q ∧ lucas (a*(2*k+1))=lucas a*q := by
  have grow : a < a*(2*k+1) := by nlinarith [Nat.mul_pos (show 0 < a by omega) hk]
  exact ⟨by have := (lucas_size a ha).2; omega,proper_quotient (positive_lucas a)
    (lucas_strict_after_one a _ (by omega) grow) (lucas_odd_multiple a k)⟩

private theorem prime_blocks_product {p x q : ℕ} (hp : Nat.Prime p) (hx : 2 ≤ x) (hq : 2 ≤ q)
    (eq : p=x*q) : False := by
  rcases hp.eq_one_or_self_of_dvd x ⟨q,eq⟩ with low | same
  · omega
  · nlinarith [Nat.mul_le_mul_left x hq]

theorem fib_prime_index (n : ℕ) (hp : Nat.Prime (Nat.fib n)) : Nat.Prime n ∨ n=4 := by
  by_cases four : n=4
  · exact Or.inr four
  left
  have hn : 2 ≤ n := by
    by_contra! small
    interval_cases n <;> norm_num at hp
  refine Nat.prime_def_lt'.2 ⟨hn,?_⟩
  intro a ha lt div
  obtain ⟨b,hb,eq⟩ := proper_quotient (by omega) lt div
  have block (u v : ℕ) (hu : 3 ≤ u) (hv : 2 ≤ v) (en : n=u*v) : False := by
    obtain ⟨large,q,hq,h⟩ := fib_factor_witness u v hu hv
    exact prime_blocks_product hp large hq (en ▸ h)
  by_cases big : 3 ≤ a
  · exact block a b big hb eq
  · have a2 : a=2 := by omega
    have bigb : 3 ≤ b := by subst a; omega
    exact block b a bigb ha (eq.trans (Nat.mul_comm a b))

/-- Without a proper factor with odd cofactor, an index is prime or a power of two. -/
theorem odd_cofactor_sieve (n : ℕ) (hn : 2 ≤ n)
    (exclude : ∀ a k, 2 ≤ a → 0 < k → n≠a*(2*k+1)) : Nat.Prime n ∨ ∃ e : ℕ, n=2^e := by
  obtain ⟨e,m,⟨k,hk⟩,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show n≠0 by omega)
  subst m
  by_cases z : k=0
  · exact Or.inr ⟨e,by simpa [z] using eq⟩
  cases e with
  | succ j =>
    have large : 2 ≤ 2^(j+1) := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
    exact False.elim (exclude _ _ large (by omega) eq)
  | zero =>
    left
    have odd : n=2*k+1 := by simpa using eq
    refine Nat.prime_def_lt'.2 ⟨hn,?_⟩
    intro a ha lt div
    obtain ⟨b,hb,ab⟩ := proper_quotient (by omega) lt div
    have parity : b%2=1 := by
      have h := congrArg (·%2) ab
      rw [odd,Nat.mul_mod a b] at h
      by_contra! bad
      have bz : b%2=0 := by omega
      simp [bz] at h
    exact exclude a (b/2) ha (by omega) (ab.trans (congrArg (a*·) (by omega)))

theorem lucas_prime_index (n : ℕ) (hp : Nat.Prime (lucas n)) :
    n=0 ∨ Nat.Prime n ∨ ∃ e : ℕ, n=2^e := by
  by_cases small : n < 2
  · interval_cases n
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨0,rfl⟩)
  right
  apply odd_cofactor_sieve n (by omega)
  intro a k ha hk eq
  obtain ⟨big,q,hq,h⟩ := lucas_factor_witness a k ha hk
  exact prime_blocks_product hp big hq (eq ▸ h)

theorem prime_index_examples : Nat.fib 4=3 ∧ Nat.Prime (Nat.fib 4) ∧
    Nat.fib 19=37*113 ∧ lucas 23=139*461 ∧ lucas 8=47 ∧ Nat.Prime (lucas 8) := by decide

theorem fib_dyadic_product (k : ℕ) :
    Nat.fib (2^k) = ∏ i ∈ Finset.range k, lucas (2^i) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ', fib_double_lucas, Finset.prod_range_succ, ih]

private theorem dyadic_prefix_dvd (i j : ℕ) (lt : i<j) : lucas (2^i) ∣ Nat.fib (2^j) := by
  rw [fib_dyadic_product]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr lt)

theorem lucas_dyadic_coprime (i j : ℕ) (lt : i<j) : (lucas (2^i)).Coprime (lucas (2^j)) := by
  have no : ¬ 3 ∣ (2:ℕ)^j := fun h => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have cop : (Nat.fib (2^j)).Coprime (lucas (2^j)) := by
    unfold Nat.Coprime
    simp [fib_lucas_gcd_exact,no]
  exact cop.coprime_dvd_left (dyadic_prefix_dvd i j lt)

theorem lucas_dyadic_new_prime (j : ℕ) (hj : 0<j) :
    ∃ p, Nat.Prime p ∧ p ∣ lucas (2^j) ∧ ∀ i<j, ¬ p ∣ lucas (2^i) := by
  have large : 2 ≤ (2:ℕ)^j := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  obtain ⟨p,hp,hit⟩ := Nat.exists_prime_and_dvd (show lucas (2^j) ≠ 1 by
    have := (lucas_size _ large).2; omega)
  refine ⟨p,hp,hit,?_⟩
  intro i hi prev
  have shared := Nat.dvd_gcd prev hit
  rw [(lucas_dyadic_coprime i j hi).gcd_eq_one] at shared
  exact hp.not_dvd_one shared

theorem lucas_dyadic_primes_unbounded (B : ℕ) :
    ∃ j p, B<p ∧ Nat.Prime p ∧ p ∣ lucas (2^j) := by
  choose f prime hit fresh using fun k : ℕ => lucas_dyadic_new_prime (k+1) (by omega)
  have separate (a b : ℕ) (h : a<b) : f a ≠ f b := by
    intro eq
    exact fresh b (a+1) (by omega) (eq ▸ hit a)
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy a b with h | h | h
    · exact (separate a b h eq).elim
    · exact h
    · exact (separate b a h eq.symm).elim
  obtain ⟨p,⟨k,rfl⟩,gt⟩ := (Set.infinite_range_of_injective inj).exists_gt B
  exact ⟨k+1,f k,gt,prime k,hit k⟩

theorem prime_power_rank_iff (p k d : ℕ) (hp : Nat.Prime p) :
    FirstZeroIndex d (p^(k+1)) ↔ d ∣ Nat.fib (p^(k+1)) ∧ ¬ d ∣ Nat.fib (p^k) := by
  have pos : 0 < p^k := pow_pos hp.pos _
  have grow : p^k < p^(k+1) := by rw [pow_succ]; nlinarith [hp.two_le]
  constructor
  · rintro ⟨_,hit,least⟩
    exact ⟨hit,fun low => (Nat.not_le_of_lt grow) (least _ pos low)⟩
  · rintro ⟨hit,miss⟩
    refine ⟨by omega, hit, ?_⟩
    intro m hm hmhit
    let g := (p^(k+1)).gcd m
    have shared : d ∣ Nat.fib g := (fib_shared_divisor _ _ _).2 ⟨hit,hmhit⟩
    obtain ⟨e,le,eq⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_left (p^(k+1)) m)
    change g=p^e at eq
    by_cases full : e=k+1
    · have bound : g ≤ m := Nat.gcd_le_right _ hm
      simpa only [eq,full] using bound
    · have sub : g ∣ p^k := eq ▸ pow_dvd_pow p (by omega : e≤k)
      exact (miss (dvd_trans shared (fib_dvd_of_index _ _ sub))).elim

theorem dyadic_divisor_rank (j d : ℕ) (hd : 1<d) (div : d ∣ lucas (2^j)) :
    FirstZeroIndex d (2^(j+1)) := by
  apply (prime_power_rank_iff 2 j d Nat.prime_two).2
  constructor
  · rw [pow_succ',fib_double_lucas]; exact dvd_mul_of_dvd_right div _
  · intro low
    have shared := Nat.dvd_gcd low div
    have no : ¬3 ∣ (2:ℕ)^j := fun h => (by decide : ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    simp [fib_lucas_gcd_exact,no] at shared
    omega

theorem dyadic_divisor_hits (j d m : ℕ) (hd : 1<d) (div : d ∣ lucas (2^j)) :
    d ∣ Nat.fib m ↔ 2^(j+1) ∣ m := fib_rank_test (dyadic_divisor_rank j d hd div) m

theorem dyadic_fib_gcd (j m : ℕ) :
    (lucas (2^j)).gcd (Nat.fib m) = if 2^(j+1) ∣ m then lucas (2^j) else 1 := by
  let a := lucas (2^j)
  change a.gcd (Nat.fib m) = if _ then a else 1
  split_ifs with hit
  · apply Nat.gcd_eq_left_iff_dvd.mpr
    have full : a ∣ Nat.fib (2^(j+1)) := by rw [pow_succ',fib_double_lucas]; exact dvd_mul_left _ _
    exact dvd_trans full (fib_dvd_of_index _ _ hit)
  · have pos := Nat.gcd_pos_of_pos_left (Nat.fib m) (positive_lucas (2^j))
    change 0<a.gcd (Nat.fib m) at pos
    by_contra! bad
    exact hit ((dyadic_divisor_hits j _ m (by omega) (Nat.gcd_dvd_left a _)).1 (Nat.gcd_dvd_right a _))

theorem dyadic_prime_rank_exists (j : ℕ) (hj : 0<j) :
    ∃ p, Nat.Prime p ∧ p ∣ lucas (2^j) ∧ FirstZeroIndex p (2^(j+1)) := by
  obtain ⟨p,hp,div,_⟩ := lucas_dyadic_new_prime j hj
  exact ⟨p,hp,div,dyadic_divisor_rank j p hp.one_lt div⟩

theorem dyadic_lucas_hits (j d m : ℕ) (hd : 1<d) (div : d ∣ lucas (2^j)) :
    d ∣ lucas m ↔ 2^j ∣ m ∧ ¬2^(j+1) ∣ m := by
  constructor
  · intro hit
    have twice := (dyadic_divisor_hits j d (2*m) hd div).1
      (show d ∣ Nat.fib (2*m) by rw [fib_double_lucas]; exact dvd_mul_of_dvd_right hit _)
    rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at twice
    refine ⟨twice,?_⟩
    intro full
    have common := Nat.dvd_gcd ((dyadic_divisor_hits j d m hd div).2 full) hit
    rw [fib_lucas_gcd] at common
    have small := Nat.le_of_dvd (by decide : 0<2) (dvd_trans common (Nat.gcd_dvd_right _ _))
    have even : 2 ∣ lucas (2^j) := (show d=2 by omega) ▸ div
    exact (by decide : ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ((lucas_even_iff _).1 even))
  · rintro ⟨⟨s,rfl⟩,miss⟩
    have odd : s%2=1 := by
      by_contra! bad
      apply miss
      refine ⟨s/2,?_⟩
      rw [pow_succ,Nat.mul_assoc]
      exact congrArg (2^j*·) (by omega)
    exact dvd_trans div (by simpa only [show 2*(s/2)+1=s by omega] using lucas_odd_multiple (2^j) (s/2))

theorem dyadic_lucas_gcd (j m : ℕ) :
    (lucas (2^j)).gcd (lucas m) =
      if 2^j ∣ m ∧ ¬2^(j+1) ∣ m then lucas (2^j) else 1 := by
  let a := lucas (2^j)
  have pos : 0<a := positive_lucas _
  change a.gcd (lucas m) = if _ then a else 1
  by_cases unit : a=1
  · simp [unit]
  split_ifs with idx
  · exact Nat.gcd_eq_left_iff_dvd.mpr ((dyadic_lucas_hits j a m (by omega) (dvd_refl _)).2 idx)
  · have gp := Nat.gcd_pos_of_pos_left (lucas m) pos
    by_contra! bad
    exact idx ((dyadic_lucas_hits j _ m (by omega) (Nat.gcd_dvd_left a _)).1 (Nat.gcd_dvd_right a _))

private theorem trace_flip (n : ℕ) :
    lucas n*Nat.fib (n+1) + lucas (n+1)*Nat.fib (n+2) =
      (Nat.fib n^2 + Nat.fib (n+1)^2) + (Nat.fib (n+1)^2 + Nat.fib (n+2)^2) := by
  rw [lucas_from_fib,Nat.fib_add_two]
  nlinarith only [congrArg (·*Nat.fib (n+1)) (lucas_trace n)]

private def evenTrace (n : ℕ) := lucas n*Nat.fib (n+1) = (Nat.fib n^2 + Nat.fib (n+1)^2)+1
private def oddTrace (n : ℕ) := lucas n*Nat.fib (n+1)+1 = Nat.fib n^2 + Nat.fib (n+1)^2

private theorem trace_switch (n : ℕ) : (evenTrace n → oddTrace (n+1)) ∧ (oddTrace n → evenTrace (n+1)) := by
  unfold evenTrace oddTrace
  have h := trace_flip n
  constructor <;> intro ih <;> simp only [show n+1+1 = n+2 by omega] at * <;> omega

theorem lucas_signed_double (k : ℕ) :
    lucas (2*k)*Nat.fib (2*k+1) = Nat.fib (2*(2*k)+1)+1 ∧
    lucas (2*k+1)*Nat.fib (2*k+2)+1 = Nat.fib (2*(2*k+1)+1) := by
  rw [two_mul (2*k),odd_double,two_mul (2*k+1),odd_double]
  change evenTrace (2*k) ∧ oddTrace (2*k+1)
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    have even := (trace_switch (2*k+1)).2 ih.2
    exact ⟨even,(trace_switch (2*k+2)).1 even⟩

theorem dyadic_negative_multiplier (j d : ℕ) (hj : 0<j) (div : d ∣ lucas (2^j)) :
    d ∣ Nat.fib (2^(j+1)+1)+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  simp only [pow_succ'] at div ⊢
  rw [← (lucas_signed_double (2^k)).1]
  exact dvd_mul_of_dvd_left div _

def FibReturn (d t : ℕ) : Prop := d ∣ Nat.fib t ∧ Nat.fib (t+1) ≡ 1 [MOD d]

def LeastFibPeriod (d t : ℕ) : Prop :=
  0<t ∧ FibReturn d t ∧ ∀ m, 0 < m → FibReturn d m → t ≤ m

theorem fib_sign_reversal (d r : ℕ) (hit : d ∣ Nat.fib r) (neg : d ∣ Nat.fib (r+1)+1) (n : ℕ) :
    d ∣ Nat.fib (r+n)+Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using hit
  | one => simpa using neg
  | more n a b =>
    rw [show r+(n+2)=r+n+2 by omega, Nat.fib_add_two, Nat.fib_add_two (n := n)]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using dvd_add a b

theorem positive_rank_period {d r : ℕ} (first : FirstZeroIndex d r)
    (pos : Nat.fib (r+1) ≡ 1 [MOD d]) : LeastFibPeriod d r :=
  ⟨first.1, ⟨first.2.1,pos⟩, fun m hm ret => first.2.2 m hm ret.1⟩

theorem double_sign_return {d t : ℕ} (hd : 2<d) (hit : d ∣ Nat.fib t) (neg : d ∣ Nat.fib (t+1)+1) :
    FibReturn d (2*t) ∧ ¬FibReturn d t := by
  have zero := Nat.modEq_zero_iff_dvd.2 neg
  have rev := Nat.modEq_zero_iff_dvd.2 (fib_sign_reversal d t hit neg (t+1))
  have unit : Nat.fib (2*t+1) ≡ 1 [MOD d] := by
    apply Nat.ModEq.add_right_cancel' (Nat.fib (t+1))
    simpa only [show t+(t+1)=2*t+1 by omega,Nat.add_comm 1 (Nat.fib (t+1))] using rev.trans zero.symm
  refine ⟨⟨dvd_trans hit (fib_dvd_of_index _ _ (dvd_mul_left t 2)),unit⟩,?_⟩
  intro ret
  have bad := (ret.2.add_right 1).symm.trans zero
  have := Nat.le_of_dvd (by decide : 0<1+1) (Nat.modEq_zero_iff_dvd.1 bad)
  omega

theorem negative_rank_period {d r : ℕ} (hd : 2<d) (first : FirstZeroIndex d r)
    (neg : d ∣ Nat.fib (r+1)+1) : LeastFibPeriod d (2*r) := by
  have low := first.1
  obtain ⟨returned,miss⟩ := double_sign_return hd first.2.1 neg
  refine ⟨by omega,returned,?_⟩
  intro m hm ret
  obtain ⟨s,eq⟩ := (fib_rank_test first m).1 ret.1
  by_cases one : s=1
  · have same : m=r := by simpa [one] using eq
    rw [same] at ret
    exact (miss ret).elim
  · have nz : s≠0 := by intro z; simp [z] at eq; omega
    nlinarith [Nat.mul_le_mul_left r (by omega : 2 ≤ s)]

theorem lucas_modulus_period (n : ℕ) (hn : 2≤n) :
    LeastFibPeriod (lucas n) (if 2 ∣ n then 4*n else 2*n) := by
  split_ifs with even
  · obtain ⟨k,eq⟩ := even
    subst n
    have neg : lucas (2*k) ∣ Nat.fib (2*(2*k)+1)+1 := (lucas_signed_double k).1 ▸ dvd_mul_right _ _
    simpa only [show 4*(2*k)=2*(2*(2*k)) by omega] using
      negative_rank_period (lucas_size _ hn).2 (lucas_index_rank _ hn) neg
  · have eq : n=2*(n/2)+1 := by omega
    have pos := (lucas_signed_double (n/2)).2.symm
    rw [← eq] at pos
    apply positive_rank_period (lucas_index_rank _ hn)
    rw [pos]
    simp

theorem dyadic_divisor_period (j d : ℕ) (hj : 0<j) (hd : 1<d) (div : d ∣ lucas (2^j)) :
    LeastFibPeriod d (2^(j+2)) := by
  have two : d≠2 := by
    rintro rfl
    exact (by decide : ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ((lucas_even_iff _).1 div))
  rw [show j+2=(j+1)+1 by omega,pow_succ']
  exact negative_rank_period (by omega) (dyadic_divisor_rank j d hd div) (dyadic_negative_multiplier j d hj div)

theorem fib_return_shift {d t : ℕ} (ret : FibReturn d t) (n : ℕ) :
    Nat.fib (t+n) ≡ Nat.fib n [MOD d] := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using Nat.modEq_zero_iff_dvd.2 ret.1
  | one => simpa using ret.2
  | more n a b =>
    rw [show t+(n+2)=t+n+2 by omega,Nat.fib_add_two,Nat.fib_add_two (n := n)]
    exact a.add b

theorem fib_period_test {d t : ℕ} (period : LeastFibPeriod d t) (m : ℕ) :
    FibReturn d m ↔ t ∣ m := by
  have shift (k n : ℕ) : Nat.fib (t*k+n) ≡ Nat.fib n [MOD d] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [Nat.mul_succ,show t*k+t+n=t+(t*k+n) by omega]
      exact (fib_return_shift period.2.1 _).trans ih
  let a := m%t
  have eq : t*(m/t)+a=m := by simpa only [a,Nat.add_comm] using Nat.mod_add_div m t
  have f : Nat.fib m ≡ Nat.fib a [MOD d] := eq ▸ shift (m/t) a
  have g : Nat.fib (m+1) ≡ Nat.fib (a+1) [MOD d] := by
    simpa only [← Nat.add_assoc,eq] using shift (m/t) (a+1)
  constructor
  · intro ret
    have red : FibReturn d a :=
      ⟨Nat.modEq_zero_iff_dvd.1 (f.symm.trans (Nat.modEq_zero_iff_dvd.2 ret.1)),g.symm.trans ret.2⟩
    apply Nat.dvd_of_mod_eq_zero
    by_contra nz
    have lt := Nat.mod_lt m period.1
    have le := period.2.2 a (by dsimp [a]; omega) red
    exact (Nat.not_le_of_lt lt) le
  · intro div
    have z : a=0 := Nat.mod_eq_zero_of_dvd div
    rw [z] at f g
    exact ⟨Nat.modEq_zero_iff_dvd.1 (by simpa using f),by simpa using g⟩

theorem lucas_modulus_period_all (n : ℕ) :
    LeastFibPeriod (lucas n) (if n=0 then 3 else if n=1 then 1 else if 2 ∣ n then 4*n else 2*n) := by
  match n with
  | 0 =>
    change LeastFibPeriod 2 3
    apply positive_rank_period ((rank_certificate 2 3).2 (by decide))
    decide
  | 1 =>
    change LeastFibPeriod 1 1
    exact ⟨by decide, ⟨by decide,by decide⟩,fun _ hm _ => hm⟩
  | n+2 => simpa using lucas_modulus_period (n+2) (by omega)

theorem period_from_return {d t : ℕ} (pos : 0<t) (ret : FibReturn d t) :
    ∃ q, LeastFibPeriod d q ∧ q ∣ t := by
  classical
  have h : ∃ q, 0<q ∧ FibReturn d q := ⟨t,pos,ret⟩
  have per : LeastFibPeriod d (Nat.find h) :=
    ⟨(Nat.find_spec h).1,(Nat.find_spec h).2,fun m hm hr => Nat.find_min' h ⟨hm,hr⟩⟩
  exact ⟨_,per,(fib_period_test per t).1 ret⟩

theorem prime_power_period_certificate {d r p : ℕ} (first : FirstZeroIndex d r) (hp : Nat.Prime p) (k : ℕ) :
    LeastFibPeriod d (r*p^(k+1)) ↔ FibReturn d (r*p^(k+1)) ∧ ¬FibReturn d (r*p^k) := by
  have lo : 0 < r*p^k := Nat.mul_pos first.1 (pow_pos hp.pos _)
  have grow : r*p^k < r*p^(k+1) := by
    rw [pow_succ,← Nat.mul_assoc]
    nlinarith [hp.two_le]
  constructor
  · intro per
    exact ⟨per.2.1,fun small => (Nat.not_le_of_lt grow) (per.2.2 _ lo small)⟩
  · rintro ⟨ret,miss⟩
    obtain ⟨q,per,upper⟩ := period_from_return (by omega) ret
    obtain ⟨b,eq⟩ := (fib_rank_test first q).1 per.2.1.1
    rw [eq,Nat.mul_dvd_mul_iff_left first.1] at upper
    obtain ⟨i,hi,bi⟩ := (Nat.dvd_prime_pow hp).1 upper
    by_cases last : i=k+1
    · rwa [eq,bi,last] at per
    · have divides : q ∣ r*p^k := eq ▸ bi ▸ Nat.mul_dvd_mul_left r (pow_dvd_pow p (by omega : i≤k))
      exact (miss ((fib_period_test per _).2 divides)).elim

private theorem double_balance (n : ℕ) :
    Nat.fib n*lucas (n+1)+lucas n*Nat.fib (n+1)=2*Nat.fib (2*n+1) := by
  rw [two_mul n,odd_double,lucas_from_fib]
  nlinarith only [congrArg (·*Nat.fib (n+1)) (lucas_trace n)]

theorem fib_signed_double (k : ℕ) :
    Nat.fib (2*(2*k)+1)=Nat.fib (2*k)*lucas (2*k+1)+1 ∧
    Nat.fib (2*(2*k+1)+1)+1=Nat.fib (2*k+1)*lucas (2*k+2) := by
  obtain ⟨a,b⟩ := lucas_signed_double k
  have e := double_balance (2*k)
  have o := double_balance (2*k+1)
  rw [show 2*k+1+1=2*k+2 by omega] at o
  constructor <;> omega

theorem fib_first_hit_successor (n : ℕ) (hn : 4 ≤ n) :
    Nat.fib (n+1) % Nat.fib n=Nat.fib (n-1) ∧ 1<Nat.fib (n-1) ∧ Nat.fib (n-1)<Nat.fib n := by
  have large : Nat.fib 3 ≤ Nat.fib (n-1) := Nat.fib_mono (by omega)
  have small : Nat.fib (n-1)<Nat.fib n := (Nat.fib_lt_fib (by omega)).2 (by omega)
  have step : Nat.fib (n+1)=Nat.fib (n-1)+Nat.fib n := by
    simpa only [show n-1+2=n+1 by omega,show n-1+1=n by omega] using (@Nat.fib_add_two (n-1))
  rw [step,Nat.add_mod_right,Nat.mod_eq_of_lt small]
  exact ⟨rfl,by change 2 ≤ Nat.fib (n-1) at large; omega,small⟩

theorem fib_modulus_period (n : ℕ) (hn : 4 ≤ n) :
    LeastFibPeriod (Nat.fib n) (if 2 ∣ n then 2*n else 4*n) := by
  have first := fib_index_rank n (by omega)
  obtain ⟨res,lo,lt⟩ := fib_first_hit_successor n hn
  have twice : Nat.fib n ∣ Nat.fib (2*n) := fib_dvd_of_index _ _ (dvd_mul_left _ _)
  split_ifs with even
  · have cert := (prime_power_period_certificate first Nat.prime_two 0).2
    simp only [zero_add,pow_one,pow_zero,mul_one,Nat.mul_comm n 2] at cert
    apply cert
    obtain ⟨k,eq⟩ := even
    subst n
    refine ⟨⟨twice,?_⟩,?_⟩
    · rw [(fib_signed_double k).1]; simp
    · rintro ⟨_,one⟩
      change Nat.fib (2*k+1) % Nat.fib (2*k)=1 % Nat.fib (2*k) at one
      rw [res,Nat.mod_eq_of_lt (by omega)] at one
      omega
  · obtain ⟨k,eq⟩ : ∃ k, n=2*k+1 := ⟨n/2,by omega⟩
    have neg : Nat.fib n ∣ Nat.fib (2*n+1)+1 := by rw [eq,(fib_signed_double k).2]; exact dvd_mul_right _ _
    have pair := double_sign_return (by omega) twice neg
    have cert := (prime_power_period_certificate first Nat.prime_two 1).2
    rw [show n*2^(1+1)=4*n by ring,show n*2^1=2*n by ring] at cert
    exact cert ⟨by simpa only [show 2*(2*n)=4*n by omega] using pair.1,pair.2⟩

theorem fib_modulus_period_all (n t : ℕ) :
    LeastFibPeriod (Nat.fib n) t ↔ 0<n ∧ t=(if n≤2 then 1 else if n=3 then 3 else if 2 ∣ n then 2*n else 4*n) := by
  by_cases z : n=0
  · subst n
    constructor
    · intro per
      have zero : Nat.fib t=0 := Nat.zero_dvd.mp per.2.1.1
      have pos := Nat.fib_pos.mpr per.1
      omega
    · rintro ⟨h,_⟩; omega
  · have per : LeastFibPeriod (Nat.fib n) (if n≤2 then 1 else if n=3 then 3 else if 2 ∣ n then 2*n else 4*n) := by
      by_cases small : n≤2
      · interval_cases n
        · contradiction
        · exact lucas_modulus_period_all 1
        · exact lucas_modulus_period_all 1
      · by_cases three : n=3
        · subst n; exact lucas_modulus_period_all 0
        · simpa [small,three] using fib_modulus_period n (by omega)
    constructor
    · intro other
      exact ⟨by omega, Nat.le_antisymm (other.2.2 _ per.1 per.2.1) (per.2.2 _ other.1 other.2.1)⟩
    · rintro ⟨_,rfl⟩; exact per

/-- Addition in the Lucas and Fibonacci coordinates of a power of the golden ratio. -/
theorem lucas_fib_add_coordinates (m n : ℕ) :
    2*lucas (m+n) = lucas m*lucas n + 5*Nat.fib m*Nat.fib n ∧
    2*Nat.fib (m+n) = Nat.fib m*lucas n + lucas m*Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucas, Nat.mul_comm]
  | one =>
    have tr := lucas_trace m
    rw [lucas_from_fib]
    simp only [show lucas 1 = 1 by rfl,Nat.fib_one,mul_one]
    constructor <;> omega
  | more n h i =>
    rw [← Nat.add_assoc,show lucas (m+n+2)=lucas (m+n)+lucas (m+n+1) by rfl,
      Nat.fib_add_two,show lucas (n+2)=lucas n+lucas (n+1) by rfl,Nat.fib_add_two]
    rcases h with ⟨h₁,h₂⟩
    rcases i with ⟨i₁,i₂⟩
    simp only [← Nat.add_assoc] at i₁ i₂
    constructor <;> nlinarith

/-- After scaling by two, the error in the linear Fibonacci term contains a cube. -/
theorem fib_multiple_expansion (m k : ℕ) : ∃ a b : ℕ,
    2^(k+1)*lucas (m*(k+1)) = 2*lucas m^(k+1) + Nat.fib m^2*a ∧
    2^(k+1)*Nat.fib (m*(k+1)) =
      2*(k+1)*Nat.fib m*lucas m^k + Nat.fib m^3*b := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp [Nat.mul_comm]⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    let f := Nat.fib m
    let z := lucas m
    refine ⟨z*a + 5*(2*(k+1)*z^k+f^2*b), a+z*b, ?_, ?_⟩
    all_goals
      rw [Nat.mul_succ, pow_succ 2, Nat.mul_assoc]
    · rw [(lucas_fib_add_coordinates (m*(k+1)) m).1]
      dsimp [z,f]
      linear_combination (norm := ring_nf) (lucas m)*ha + 5*(Nat.fib m)*hb
    · rw [(lucas_fib_add_coordinates (m*(k+1)) m).2]
      dsimp [z,f]
      linear_combination (norm := ring_nf) (Nat.fib m)*ha + (lucas m)*hb

/-- Any divisor of the prime square sees the same divisibility in the quotient
of Fibonacci numbers as in the index multiplier. -/
theorem fib_quotient_square_test {p m k h : ℕ} (prime : p.Prime) (hp : 2 < p)
    (hm : 0 < m) (hit : p ∣ Nat.fib m) (dh : h ∣ p^2) :
    h ∣ Nat.fib (m*k)/Nat.fib m ↔ h ∣ k := by
  cases k with
  | zero => simp
  | succ k =>
    let f := Nat.fib m
    let z := lucas m
    let q := Nat.fib (m*(k+1))/f
    have pos : 0 < f := Nat.fib_pos.mpr hm
    have eq : q*f=Nat.fib (m*(k+1)) :=
      Nat.div_mul_cancel (fib_dvd_of_index _ _ (dvd_mul_right ..))
    obtain ⟨_,b,_,hb⟩ := fib_multiple_expansion m k
    have prod : f * (2^(k+1)*q) = f*(2*(k+1)*z^k+f^2*b) := by
      calc
        _ = 2^(k+1)*(q*f) := by ring
        _ = _ := by rw [eq,hb]; dsimp [z,f]; ring
    have reduced := Nat.eq_of_mul_eq_mul_left pos prod
    have small : ¬p ∣ 2 := fun d => (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) d)
    have cop2 := (prime.coprime_iff_not_dvd.mpr small).pow_left 2
    have copz : p.Coprime z := prime.coprime_iff_not_dvd.mpr (by
      intro hz; have g := Nat.dvd_gcd hit hz; rw [fib_lucas_gcd] at g
      exact small (dvd_trans g (Nat.gcd_dvd_right ..)))
    have error : h ∣ f^2*b := dvd_mul_of_dvd_left (dvd_trans dh (pow_dvd_pow_of_dvd hit 2)) b
    change h ∣ q ↔ _
    rw [← ((cop2.coprime_dvd_left dh).pow_right (k+1)).dvd_mul_left, reduced,
      Nat.dvd_add_left error, ((copz.pow_left 2).coprime_dvd_left dh |>.pow_right k).dvd_mul_right,
      (cop2.coprime_dvd_left dh).dvd_mul_left]

/-- Exact p-adic lifting for Fibonacci numbers at multiples of a positive zero index. -/
theorem fib_odd_prime_lte {p m k : ℕ} (prime : p.Prime) (hp : 2 < p) (hm : 0 < m)
    (hk : 0 < k) (hit : p ∣ Nat.fib m) :
    padicValNat p (Nat.fib (m*k)) = padicValNat p (Nat.fib m) + padicValNat p k := by
  have : Fact p.Prime := ⟨prime⟩
  have local_step {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hit : p ∣ Nat.fib m)
      (short : ¬p^2 ∣ k) :
      padicValNat p (Nat.fib (m*k)) = padicValNat p (Nat.fib m) + padicValNat p k := by
    let f := Nat.fib m
    let q := Nat.fib (m*k)/f
    have feq : q*f=Nat.fib (m*k) := Nat.div_mul_cancel (fib_dvd_of_index _ _ (dvd_mul_right ..))
    have fp : 0 < f := Nat.fib_pos.mpr hm
    have full := Nat.fib_pos.mpr (Nat.mul_pos hm hk)
    have qp : q ≠ 0 := fun h => by rw [← feq,h,zero_mul] at full; omega
    have cert := @fib_quotient_square_test p m k
    have one : 1 ≤ padicValNat p q ↔ 1 ≤ padicValNat p k := by
      simpa only [← padicValNat_dvd_iff_le qp, ← padicValNat_dvd_iff_le hk.ne',pow_one]
        using (show p^1 ∣ q ↔ p^1 ∣ k from cert prime hp hm hit (pow_dvd_pow p (by decide)))
    have two : ¬2 ≤ padicValNat p q := fun h => short ((cert prime hp hm hit (dvd_refl _)).mp
      ((padicValNat_dvd_iff_le qp).mpr h))
    have two' : ¬2 ≤ padicValNat p k := fun h => short ((padicValNat_dvd_iff_le hk.ne').mpr h)
    rw [←feq,padicValNat.mul qp fp.ne']; change _ = padicValNat p f + _
    omega
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases sq : p^2 ∣ k
    · have div := dvd_trans (show p ∣ p^2 by simp [pow_two]) sq
      obtain ⟨t,rfl⟩ := div
      have ht : 0 < t := Nat.pos_of_mul_pos_left hk
      have lt : t<p*t := by nlinarith
      have base := local_step hm prime.pos hit (by intro d; have := Nat.le_of_dvd prime.pos d; nlinarith [sq_nonneg (p-1:ℤ)])
      have next := ih t lt (Nat.mul_pos hm prime.pos) ht (dvd_trans hit (fib_dvd_of_index _ _ (dvd_mul_right m p)))
      rw [←Nat.mul_assoc,next,base,padicValNat.mul prime.ne_zero ht.ne',Nat.add_assoc]
    · exact local_step hm hk hit sq

theorem fib_valuation_from_rank {p r n : ℕ} (prime : p.Prime) (hp : 2 < p)
    (first : FirstZeroIndex p r) (hn : 0 < n) :
    padicValNat p (Nat.fib n) =
      if r ∣ n then padicValNat p (Nat.fib r) + padicValNat p (n/r) else 0 := by
  split
  · next h =>
      obtain ⟨k,rfl⟩ := h
      simpa [Nat.mul_div_cancel_left _ first.1] using
        fib_odd_prime_lte prime hp first.1 (Nat.pos_of_mul_pos_left hn) first.2.1
  · next h => exact padicValNat.eq_zero_of_not_dvd (fun hit => h ((fib_rank_test first n).mp hit))

theorem lucas_valuation_from_rank {p r n : ℕ} (prime : p.Prime) (hp : 2 < p)
    (first : FirstZeroIndex p r) (hn : 0 < n) :
    padicValNat p (lucas n) = if r ∣ 2*n ∧ ¬ r ∣ n then
      padicValNat p (Nat.fib r) + padicValNat p (2*n/r) else 0 := by
  have : Fact p.Prime := ⟨prime⟩
  have pos : 0 < lucas n := by
    cases n with
    | zero => decide
    | succ i => rw [lucas_from_fib]; have := Nat.fib_pos.mpr (show 0 < i+1 by omega); omega
  have dbl := fib_valuation_from_rank prime hp first (show 0<2*n by omega)
  rw [fib_double_lucas,padicValNat.mul (Nat.fib_pos.mpr hn).ne' pos.ne'] at dbl
  by_cases single : r ∣ n
  · have small : ¬p ∣ lucas n := by
      intro hl; have g := Nat.dvd_gcd ((fib_rank_test first n).mpr single) hl
      rw [fib_lucas_gcd] at g
      exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide : 0<2) (dvd_trans g (Nat.gcd_dvd_right ..)))
    simp [single, padicValNat.eq_zero_of_not_dvd small]
  · have miss := padicValNat.eq_zero_of_not_dvd (fun h => single ((fib_rank_test first n).mp h))
    simpa [single,miss] using dbl

/-- Six shifts multiply each coordinate by five modulo eight. -/
theorem six_step_mod_eight {u : ℕ → ℕ} (step : Follows u) (n : ℕ) :
    u (n+6)%8 = (5*u n)%8 := by
  have block := addition step n 5
  change u (n+6)=5*u n+8*u (n+1) at block
  rw [block]; omega

theorem dyadic_seed_residues (k : ℕ) :
    Nat.fib (6*k+3)%8=2 ∧ lucas (6*k+3)%8=4 ∧ lucas (6*k)%8=2 := by
  have shift (i : ℕ) := six_step_mod_eight (u:=Nat.fib) (fun _ => Nat.fib_add_two) i
  have trace (i : ℕ) := six_step_mod_eight (u:=lucas) (fun _ => rfl) i
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 6*(k+1)+3=(6*k+3)+6 by omega, show 6*(k+1)=6*k+6 by omega,
      shift,trace,trace]
    omega

private theorem dyadic_small_order {x : ℕ} (hx : 0 < x) :
    (x%8=2 → padicValNat 2 x=1) ∧ (x%8=4 → padicValNat 2 x=2) := by
  have one := @padicValNat_dvd_iff_le 2 inferInstance x 1 hx.ne'
  have two := @padicValNat_dvd_iff_le 2 inferInstance x 2 hx.ne'
  have three := @padicValNat_dvd_iff_le 2 inferInstance x 3 hx.ne'
  norm_num at one two three
  omega

theorem lucas_two_valuation (n : ℕ) :
    padicValNat 2 (lucas n) = if 6 ∣ n then 1 else if 3 ∣ n then 2 else 0 := by
  have bounds := dyadic_small_order (positive_lucas n)
  split
  · next div => obtain ⟨k,rfl⟩ := div; exact bounds.1 (dyadic_seed_residues k).2.2
  · next six =>
      split
      · next three =>
          have idx : n=6*(n/6)+3 := by omega
          exact bounds.2 (idx ▸ (dyadic_seed_residues (n/6)).2.1)
      · next miss => exact padicValNat.eq_zero_of_not_dvd (fun h => miss ((lucas_even_iff n).mp h))

theorem fib_two_valuation (n : ℕ) (hn : 0 < n) :
    padicValNat 2 (Nat.fib n) = if 6 ∣ n then padicValNat 2 n+2 else if 3 ∣ n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases six : 6 ∣ n
    · let t := n/2
      have eq : 2*t=n := by dsimp [t]; omega
      have ht : 0 < t := by omega
      have div : 3 ∣ t := by omega
      have prev := ih t (by omega) ht
      have dbl := congrArg (padicValNat 2) (fib_double_lucas t)
      rw [eq,padicValNat.mul (Nat.fib_pos.mpr ht).ne' (positive_lucas t).ne',lucas_two_valuation,prev] at dbl
      have scaled := padicValNat.mul (p:=2) (by decide : 2≠0) ht.ne'
      rw [eq,show padicValNat 2 2=1 by simp] at scaled
      by_cases even : 6 ∣ t
      · simp [six,even] at dbl ⊢; omega
      · have miss : ¬2 ∣ t := by omega
        have zero := padicValNat.eq_zero_of_not_dvd miss
        simp [six,even,div] at dbl ⊢; omega
    · by_cases three : 3 ∣ n
      · have idx : 6*(n/6)+3=n := by omega
        have res := (dyadic_seed_residues (n/6)).1
        rw [idx] at res
        simpa [six,three] using (dyadic_small_order (Nat.fib_pos.mpr hn)).1 res
      · simpa [six,three] using padicValNat.eq_zero_of_not_dvd (fun h => three ((fib_even_index n).mp h))

private theorem first_from_divisibility {d r : ℕ} (hr : 0 < r)
    (test : ∀ n, 0 < n → (d ∣ Nat.fib n ↔ r ∣ n)) : FirstZeroIndex d r :=
  ⟨hr,(test r hr).mpr (dvd_refl _),fun n hn hit => Nat.le_of_dvd hn ((test n hn).mp hit)⟩

/-- The first zero modulo each positive power of two. -/
theorem two_power_rank (j : ℕ) :
    FirstZeroIndex (2^(j+1)) (if j=0 then 3 else 6*2^(j-2)) := by
  cases j with
  | zero => exact (rank_certificate 2 3).2 (by decide)
  | succ j =>
    simp only [Nat.succ_ne_zero,ite_false]
    apply first_from_divisibility (by positivity)
    intro n hn
    rw [padicValNat_dvd_iff_le (Nat.fib_pos.mpr hn).ne',fib_two_valuation n hn]
    by_cases six : 6 ∣ n
    · obtain ⟨k,rfl⟩ := six
      have hk : 0 < k := Nat.pos_of_mul_pos_left hn
      have v6 : padicValNat 2 6=1 := by
        have eq := padicValNat.mul (p:=2) (by decide : 2≠0) (by decide : 3≠0)
        simpa [padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)] using eq
      simp only [dvd_mul_right,ite_true,padicValNat.mul (by decide : 6≠0) hk.ne',v6,
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 6),padicValNat_dvd_iff_le hk.ne']
      omega
    · have no : ¬6*2^(j+1-2) ∣ n := fun h => six (dvd_trans (dvd_mul_right ..) h)
      simp only [six,ite_false,no,iff_false]; split <;> omega

/-- The first zero modulo an odd prime power, including extra powers at the original rank. -/
theorem odd_prime_power_rank {p r : ℕ} (prime : p.Prime) (hp : 2 < p)
    (first : FirstZeroIndex p r) (j : ℕ) :
    FirstZeroIndex (p^(j+1)) (r*p^(j+1-padicValNat p (Nat.fib r))) := by
  have : Fact p.Prime := ⟨prime⟩
  apply first_from_divisibility (Nat.mul_pos first.1 (pow_pos prime.pos _))
  intro n hn
  rw [padicValNat_dvd_iff_le (Nat.fib_pos.mpr hn).ne',fib_valuation_from_rank prime hp first hn]
  by_cases div : r ∣ n
  · obtain ⟨k,rfl⟩ := div
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ first.1,
      Nat.mul_dvd_mul_iff_left first.1,padicValNat_dvd_iff_le hk.ne']
    omega
  · have no : ¬r*p^(j+1-padicValNat p (Nat.fib r)) ∣ n := fun h => div (dvd_trans (dvd_mul_right ..) h)
    simp [div,no]

/-- A positive zero is the first precisely when every prime cofactor index misses. -/
theorem rank_prime_factor_test {d n : ℕ} (hn : 0<n) :
    FirstZeroIndex d n ↔ d ∣ Nat.fib n ∧
      ∀ k q, Nat.Prime q → n=k*q → ¬d ∣ Nat.fib k := by
  constructor
  · rintro ⟨_,hit,least⟩
    refine ⟨hit,?_⟩
    intro k q pr eq h
    have hk : 0<k := by by_contra! hz; simp_all
    have lt : k<k*q := by simpa using Nat.mul_lt_mul_of_pos_left pr.one_lt hk
    exact lt.not_ge (eq ▸ least k hk h)
  · rintro ⟨hit,miss⟩
    refine ⟨hn,hit,?_⟩
    intro m hm other
    by_contra! early
    let g := n.gcd m
    have small : g<n := lt_of_le_of_lt (Nat.gcd_le_right n hm) early
    obtain ⟨s,eq⟩ := Nat.gcd_dvd_left n m
    change n=g*s at eq
    obtain ⟨q,pr,w,fac⟩ := Nat.exists_prime_and_dvd (show s≠1 by rintro rfl; omega)
    have shared := (fib_shared_divisor n m d).2 ⟨hit,other⟩
    exact miss (g*w) q pr (by rw [eq,fac]; ring) (dvd_trans shared (fib_dvd_of_index g (g*w) (dvd_mul_right ..)))

theorem semiprime_rank_iff {a b d : ℕ} (pa : Nat.Prime a) (pb : Nat.Prime b) :
    FirstZeroIndex d (a*b) ↔ d ∣ Nat.fib (a*b) ∧ ¬d ∣ Nat.fib a ∧ ¬d ∣ Nat.fib b := by
  rw [rank_prime_factor_test (Nat.mul_pos pa.pos pb.pos)]
  constructor
  · rintro ⟨hit,miss⟩
    exact ⟨hit,miss a b pb rfl,miss b a pa (Nat.mul_comm ..)⟩
  · rintro ⟨hit,ma,mb⟩
    refine ⟨hit,?_⟩
    intro k q pq eq
    have div : q ∣ a*b := eq ▸ dvd_mul_left ..
    rcases pq.dvd_mul.mp div with da | db
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq pq pa).mp da
      have same : b=k := Nat.eq_of_mul_eq_mul_left pq.pos (eq.trans (Nat.mul_comm ..))
      simpa [same] using mb
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq pq pb).mp db
      have same : a=k := Nat.eq_of_mul_eq_mul_right pq.pos eq
      simpa [same] using ma

theorem prime_index_divisor_rank {n d : ℕ} (pr : Nat.Prime n) (big : 1<d) (hit : d ∣ Nat.fib n) :
    FirstZeroIndex d n := by
  have test := prime_power_rank_iff n 0 d pr
  simpa using test.mpr (by simpa [Nat.dvd_one] using And.intro hit (show d≠1 by omega))

theorem prime_index_primitive_exists {n : ℕ} (pr : Nat.Prime n) (hn : 3≤n) :
    ∃ p, Nat.Prime p ∧ FirstZeroIndex p n := by
  have big : 2≤Nat.fib n := Nat.fib_mono hn
  obtain ⟨p,pp,hit⟩ := Nat.exists_prime_and_dvd (show Nat.fib n≠1 by omega)
  exact ⟨p,pp,prime_index_divisor_rank pr pp.one_lt hit⟩

theorem twice_prime_lucas_rank {n d : ℕ} (pr : Nat.Prime n) (big : 2<d) (hit : d ∣ lucas n) :
    FirstZeroIndex d (2*n) := by
  apply (semiprime_rank_iff Nat.prime_two pr).mpr
  refine ⟨by rw [fib_double_lucas]; exact dvd_mul_of_dvd_right hit _,by simpa using (show d≠1 by omega),?_⟩
  intro f
  have g := Nat.dvd_gcd f hit
  rw [fib_lucas_gcd] at g
  have := Nat.le_of_dvd (by decide : 0<2) (dvd_trans g (Nat.gcd_dvd_right ..))
  omega

theorem twice_prime_primitive_exists {n : ℕ} (pr : Nat.Prime n) (hn : 3<n) :
    ∃ p, Nat.Prime p ∧ p ∣ lucas n ∧ FirstZeroIndex p (2*n) := by
  have size := (lucas_size n (by omega)).2
  obtain ⟨p,pp,hit⟩ := Nat.exists_prime_and_dvd (show lucas n≠1 by omega)
  have big : 2<p := by
    by_contra! small
    obtain rfl : p=2 := by have := pp.two_le; omega
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp ((lucas_even_iff n).mp hit)
    omega
  exact ⟨p,pp,hit,twice_prime_lucas_rank pr big hit⟩

/-- Integral remainders for one block coordinate and its successor. -/
theorem fib_quotient_expansion (s k : ℕ) :
    ∃ u v, Nat.fib ((s+1)*(k+1)) = Nat.fib (s+1)*((k+1)*Nat.fib s^k+Nat.fib (s+1)*u) ∧
      Nat.fib ((s+1)*(k+1)+1) = Nat.fib s^(k+1)+Nat.fib (s+1)*v := by
  let f := Nat.fib (s+1)
  let a := Nat.fib s
  induction k with
  | zero => exact ⟨0,1,by simp,by simp [Nat.fib_add_two]⟩
  | succ k ih =>
    obtain ⟨u,v,h,g⟩ := ih
    let t := (s+1)*(k+1)
    change Nat.fib t = f*((k+1)*a^k+f*u) at h
    change Nat.fib (t+1) = a^(k+1)+f*v at g
    have first := addition (u:=Nat.fib) (fun _ => Nat.fib_add_two) t s
    have next := addition (u:=Nat.fib) (fun _ => Nat.fib_add_two) t (s+1)
    have eq : (s+1)*(k+1+1)=t+s+1 := by dsimp [t]; ring
    refine ⟨a*u+v,Nat.fib t+a*v+Nat.fib (t+1),?_,?_⟩
    · rw [eq,first]
      change a*Nat.fib t+f*Nat.fib (t+1)=f*((k+1+1)*a^(k+1)+f*(a*u+v))
      rw [h,g,pow_succ]; ring
    · rw [eq,show t+s+1+1=t+(s+1)+1 by omega,next,Nat.fib_add_two]
      change f*Nat.fib t+(a+f)*Nat.fib (t+1)=a^(k+1+1)+f*(Nat.fib t+a*v+Nat.fib (t+1))
      rw [g,pow_succ a (k+1)]; ring

/-- Every divisor of the base Fibonacci term detects the index multiplier in the quotient. -/
theorem fib_quotient_divisor_test {m d : ℕ} (hm : 0 < m) (base : d ∣ Nat.fib m) (k : ℕ) :
    d ∣ Nat.fib (m*k)/Nat.fib m ↔ d ∣ k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨u,_,eq,_⟩ := fib_quotient_expansion s k
    have cop : d.Coprime (Nat.fib s) := (show (Nat.fib (s+1)).Coprime (Nat.fib s) from
      (Nat.coprime_comm.mp (fib_coprime s))).coprime_dvd_left base
    rw [eq,Nat.mul_div_cancel_left _ (Nat.fib_pos.mpr hm),Nat.dvd_add_left (dvd_mul_of_dvd_left base u),
      (cop.pow_right k).dvd_mul_right]

theorem fib_quotient_gcd {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (Nat.fib m).gcd (Nat.fib (m*k)/Nat.fib m) = (Nat.fib m).gcd k := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    exact (fib_quotient_divisor_test hm (Nat.gcd_dvd_left ..) k).mp (Nat.gcd_dvd_right ..)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    exact (fib_quotient_divisor_test hm (Nat.gcd_dvd_left ..) k).mpr (Nat.gcd_dvd_right ..)

theorem fib_block_growth {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (2*k+1)*Nat.fib m ≤ Nat.fib (m*(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let t := m*(k+1)
    have h : m ≤ t := by dsimp [t]; nlinarith
    have low := Nat.fib_mono (show m ≤ t+1 by omega)
    have bound := Nat.fib_mono (show t+3 ≤ m*(k+1+1) by dsimp [t]; nlinarith)
    rw [Nat.fib_add_two (n:=t+1),Nat.fib_add_two (n:=t)] at bound
    change (2*k+1)*Nat.fib m ≤ Nat.fib t at ih
    nlinarith

theorem prime_multiplier_new_divisor {m q : ℕ} (hm : 3 ≤ m) (pr : q.Prime) (hq : 2 < q) :
    ∃ p, p.Prime ∧ p ∣ Nat.fib (m*q)/Nat.fib m ∧ ¬p ∣ Nat.fib m := by
  let x := Nat.fib (m*q)/Nat.fib m
  have hp : 0 < m := by omega
  have fp := Nat.fib_pos.mpr hp
  have fac : x*Nat.fib m=Nat.fib (m*q) := Nat.div_mul_cancel (fib_dvd_of_index _ _ (dvd_mul_right ..))
  have grow := fib_block_growth hm (q-1)
  rw [show q-1+1=q by omega,←fac] at grow
  have big : q < x := by
    have le := Nat.le_of_mul_le_mul_right grow fp
    omega
  by_contra! old
  have allq (p : ℕ) (pp : p.Prime) (d : p ∣ x) : p=q :=
    (Nat.prime_dvd_prime_iff_eq pp pr).mp ((fib_quotient_divisor_test hp (old p pp d) q).mp d)
  obtain ⟨p,pp,d⟩ := Nat.exists_prime_and_dvd (show x≠1 by omega)
  obtain rfl := allq p pp d
  obtain ⟨y,eq⟩ := d
  have high : 1 < y := by by_contra! low; interval_cases y <;> omega
  obtain ⟨z,pz,dz⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
  have zx : z ∣ x := eq ▸ dvd_mul_of_dvd_right dz _
  obtain rfl := allq z pz zx
  have sq : z^2 ∣ x := by rw [eq,pow_two]; exact Nat.mul_dvd_mul_left _ dz
  have impossible := (fib_quotient_square_test pz hq hp (old z pz zx) (dvd_refl (z^2)) (k:=z)).mp sq
  have le := Nat.le_of_dvd pz.pos impossible
  nlinarith

/-- All prime-power indices starting at three possess a primitive prime divisor. -/
theorem prime_power_primitive_exists {q : ℕ} (pr : q.Prime) (k : ℕ) (big : 3 ≤ q^(k+1)) :
    ∃ p, p.Prime ∧ FirstZeroIndex p (q^(k+1)) := by
  cases k with
  | zero => simpa using prime_index_primitive_exists pr (by simpa using big)
  | succ k =>
    by_cases two : q=2
    · subst q
      obtain ⟨p,pp,_,first⟩ := dyadic_prime_rank_exists (k+1) (by omega)
      exact ⟨p,pp,first⟩
    · have hq : 2 < q := by have := pr.two_le; omega
      let m := q^(k+1)
      have hm : 3 ≤ m := by dsimp [m]; rw [pow_succ]; nlinarith [pow_pos pr.pos k]
      obtain ⟨p,pp,d,miss⟩ := prime_multiplier_new_divisor hm pr hq
      have fac : Nat.fib (m*q)/Nat.fib m*Nat.fib m=Nat.fib (m*q) :=
        Nat.div_mul_cancel (fib_dvd_of_index _ _ (dvd_mul_right ..))
      refine ⟨p,pp,(prime_power_rank_iff q (k+1) p pr).mpr ⟨?_,miss⟩⟩
      rw [pow_succ q (k+1)]; change p ∣ Nat.fib (m*q)
      rw [←fac]; exact dvd_mul_of_dvd_left d _

/-- A decreasing bound implements repeated removal of the current common divisor. -/
def stripCommon : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | fuel+1, x, a =>
    let g := x.gcd a
    if g=1 then x else stripCommon fuel (x/g) g

def fibSieve : List ℕ → ℕ → ℕ
  | [], x => x
  | k::ks, x => fibSieve ks (stripCommon x x (Nat.fib k))

def PrimeCuts (n : ℕ) (ks : List ℕ) : Prop :=
  ∀ k, k ∈ ks ↔ ∃ q, q.Prime ∧ n=k*q

theorem strip_common_step (x a d : ℕ) :
    (d ∣ x/x.gcd a ∧ d.Coprime (x.gcd a)) ↔ d ∣ x ∧ d.Coprime a := by
  have fac := Nat.div_mul_cancel (Nat.gcd_dvd_left x a)
  have same (dx : d ∣ x) : d.gcd (x.gcd a)=d.gcd a := by
    rw [← Nat.gcd_assoc,Nat.gcd_eq_left dx]
  constructor
  · rintro ⟨h,c⟩
    have dx : d ∣ x := fac ▸ dvd_mul_of_dvd_left h _
    exact ⟨dx,(same dx).symm.trans c⟩
  · rintro ⟨dx,c⟩
    have unit : d.Coprime (x.gcd a) := (same dx).trans c
    exact ⟨unit.dvd_mul_right.mp (fac.symm ▸ dx),unit⟩

theorem strip_common_spec (fuel x a d : ℕ) (pos : 0 < x) (bound : x ≤ fuel) :
    d ∣ stripCommon fuel x a ↔ d ∣ x ∧ d.Coprime a := by
  induction fuel generalizing x a with
  | zero => omega
  | succ i ih =>
    rw [stripCommon]
    split
    · next e =>
        exact ⟨fun dx => ⟨dx,(show x.Coprime a from e).coprime_dvd_left dx⟩,And.left⟩
    · next ne =>
        let g := x.gcd a
        have gp : 0 < g := Nat.gcd_pos_of_pos_left a pos
        have fac : x/g*g=x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
        have yp : 0 < x/g := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at fac; omega
        have small := Nat.div_lt_self pos (show 1 < g by change g≠1 at ne; omega)
        exact (ih (x/g) g yp (by omega)).trans (strip_common_step x a d)

theorem fib_sieve_divisors (ks : List ℕ) (x d : ℕ) (pos : 0 < x) :
    d ∣ fibSieve ks x ↔ d ∣ x ∧ ∀ k ∈ ks, d.Coprime (Nat.fib k) := by
  induction ks generalizing x with
  | nil => simp [fibSieve]
  | cons k ks ih =>
    let y := stripCommon x x (Nat.fib k)
    have yp : 0 < y := by
      by_contra! h
      have z : (0:ℕ) ∣ y := by simp [Nat.eq_zero_of_le_zero h]
      have := ((strip_common_spec x x _ 0 pos le_rfl).mp z).1
      simp_all
    change d ∣ fibSieve ks y ↔ _
    rw [ih y yp,strip_common_spec x x _ d pos le_rfl,List.forall_mem_cons]
    tauto

private theorem cut_smaller {n k : ℕ} {ks : List ℕ} (hn : 0 < n) (cuts : PrimeCuts n ks)
    (mem : k ∈ ks) : 0 < k ∧ k < n := by
  obtain ⟨q,pr,eq⟩ := (cuts k).mp mem
  have kp : 0 < k := by by_contra! z; simp_all
  exact ⟨kp,eq ▸ (by simpa using Nat.mul_lt_mul_of_pos_left pr.one_lt kp)⟩

theorem primitive_part_spec {n : ℕ} {ks : List ℕ} (hn : 0 < n) (cuts : PrimeCuts n ks) (d : ℕ) :
    d ∣ fibSieve ks (Nat.fib n) ↔ d ∣ Nat.fib n ∧ ∀ j, 0 < j → j < n → d.Coprime (Nat.fib j) := by
  rw [fib_sieve_divisors _ _ _ (Nat.fib_pos.mpr hn)]
  constructor
  · rintro ⟨div,clean⟩
    refine ⟨div,?_⟩
    intro j hj lt
    by_contra bad
    obtain ⟨p,pp,pg⟩ := Nat.exists_prime_and_dvd (show d.gcd (Nat.fib j)≠1 from bad)
    have pd := dvd_trans pg (Nat.gcd_dvd_left ..)
    have pj := dvd_trans pg (Nat.gcd_dvd_right ..)
    have first : FirstZeroIndex p n := (rank_prime_factor_test hn).mpr ⟨dvd_trans pd div,by
      intro k q pq eq hit
      have cp := clean k ((cuts k).mpr ⟨q,pq,eq⟩)
      exact pp.not_dvd_one (cp ▸ Nat.dvd_gcd pd hit)⟩
    exact lt.not_ge (first.2.2 _ hj pj)
  · exact fun ⟨h,clean⟩ => ⟨h, fun k mem => clean k (cut_smaller hn cuts mem).1 (cut_smaller hn cuts mem).2⟩

theorem primitive_part_prime_powers {n p : ℕ} {ks : List ℕ} (hn : 0 < n)
    (cuts : PrimeCuts n ks) (pp : p.Prime) (e : ℕ) :
    p^(e+1) ∣ fibSieve ks (Nat.fib n) ↔ p^(e+1) ∣ Nat.fib n ∧ FirstZeroIndex p n := by
  rw [primitive_part_spec hn cuts]
  have base : p ∣ p^(e+1) := by rw [pow_succ]; exact dvd_mul_left ..
  constructor
  · rintro ⟨full,clean⟩
    refine ⟨full,hn,dvd_trans base full,?_⟩
    intro j hj pj
    by_contra! lt
    have cp := (clean j hj lt).coprime_dvd_left base
    exact (pp.coprime_iff_not_dvd.mp cp) pj
  · rintro ⟨full,first⟩
    exact ⟨full,fun j hj lt => (pp.coprime_iff_not_dvd.mpr (fun pj => lt.not_ge (first.2.2 j hj pj))).pow_left _⟩

theorem primitive_part_unit_iff {n : ℕ} {ks : List ℕ} (hn : 0 < n) (cuts : PrimeCuts n ks) :
    fibSieve ks (Nat.fib n)=1 ↔ ¬∃ p, p.Prime ∧ FirstZeroIndex p n := by
  have test (p : ℕ) (pp : p.Prime) : p ∣ fibSieve ks (Nat.fib n) ↔ FirstZeroIndex p n := by
    simpa [and_iff_right_of_imp (fun (h : FirstZeroIndex p n) => h.2.1)] using
      primitive_part_prime_powers hn cuts pp 0
  constructor
  · rintro eq ⟨p,pp,first⟩
    exact pp.not_dvd_one (eq ▸ (test p pp).mpr first)
  · intro no
    by_contra ne
    obtain ⟨p,pp,hit⟩ := Nat.exists_prime_and_dvd ne
    exact no ⟨p,pp,(test p pp).mp hit⟩

/-- The primitive part using the positive proper divisors of the index as cuts. -/
def primitivePart (n : ℕ) : ℕ :=
  fibSieve ((List.range n).filter fun k => 0 < k ∧ k ∣ n) (Nat.fib n)

theorem divisor_index_gcd {d n : ℕ} (hit : d ∣ Nat.fib n) (j : ℕ) :
    d.gcd (Nat.fib (n.gcd j)) = d.gcd (Nat.fib j) := by
  rw [← fib_gcd, ← Nat.gcd_assoc, Nat.gcd_eq_left hit]

theorem proper_divisor_sieve_spec {n : ℕ} (hn : 0<n) (d : ℕ) :
    d ∣ primitivePart n ↔ d ∣ Nat.fib n ∧ ∀ j, 0<j → j<n → d.Coprime (Nat.fib j) := by
  unfold primitivePart
  rw [fib_sieve_divisors _ _ _ (Nat.fib_pos.mpr hn)]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hit,clean⟩
    refine ⟨hit,fun j hj lt => ?_⟩
    have small := Nat.lt_of_le_of_lt (Nat.le_of_dvd hj (Nat.gcd_dvd_right n j)) lt
    have unit := clean (n.gcd j) ⟨small,Nat.gcd_pos_of_pos_left j hn,Nat.gcd_dvd_left ..⟩
    exact (divisor_index_gcd hit j).symm.trans unit
  · exact fun ⟨hit,clean⟩ => ⟨hit,fun k mem => clean k mem.2.1 mem.1⟩

theorem proper_divisor_sieve_prime {n p : ℕ} (hn : 0<n) (pp : p.Prime) :
    p ∣ primitivePart n ↔ FirstZeroIndex p n := by
  rw [proper_divisor_sieve_spec hn]
  constructor
  · rintro ⟨hit,clean⟩
    exact ⟨hn,hit,fun j hj pj => by
      by_contra! lt
      exact (pp.coprime_iff_not_dvd.mp (clean j hj lt)) pj⟩
  · rintro ⟨_,hit,least⟩
    exact ⟨hit,fun j hj lt => pp.coprime_iff_not_dvd.mpr (fun pj => lt.not_ge (least j hj pj))⟩

theorem proper_divisor_sieve_detects {n : ℕ} (hn : 0<n) :
    primitivePart n ≠ 1 ↔ ∃ p, p.Prime ∧ FirstZeroIndex p n := by
  constructor
  · intro ne
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd ne
    exact ⟨p,pp,(proper_divisor_sieve_prime hn pp).mp pd⟩
  · rintro ⟨p,pp,first⟩ eq
    exact pp.not_dvd_one (eq ▸ (proper_divisor_sieve_prime hn pp).mpr first)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem primitive_divisors_through_256 {n : ℕ} (pos : 0<n) (bound : n≤256) :
    (∃ p, p.Prime ∧ FirstZeroIndex p n) ↔ n≠1 ∧ n≠2 ∧ n≠6 ∧ n≠12 := by
  rw [← proper_divisor_sieve_detects pos]
  have grid : ((List.range 257).filter fun k => primitivePart k = 1) = [1,2,6,12] := by decide
  have mem : n ∈ List.range 257 := List.mem_range.mpr (by omega)
  have flag := Iff.of_eq (congrArg (fun l : List ℕ => n ∈ l) grid)
  simp only [List.mem_filter, mem, true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
    or_false] at flag
  tauto

theorem proper_divisor_sieve_agrees {n : ℕ} {ks : List ℕ} (hn : 0<n) (cuts : PrimeCuts n ks) :
    primitivePart n = fibSieve ks (Nat.fib n) := by
  have same (d : ℕ) : d ∣ primitivePart n ↔ d ∣ fibSieve ks (Nat.fib n) :=
    (proper_divisor_sieve_spec hn d).trans (primitive_part_spec hn cuts d).symm
  exact Nat.dvd_antisymm ((same _).mp (dvd_refl _)) ((same _).mpr (dvd_refl _))

/-- The extra factor of two accounts for the first even multiple of an odd zero index. -/
theorem old_prime_power_lift {p m k e : ℕ} (pr : p.Prime) (hm : 0 < m) (hk : 0 < k)
    (hit : p ∣ Nat.fib m) (power : p^e ∣ Nat.fib (m*k)) :
    p^e ∣ Nat.fib m * (2*k) := by
  have : Fact p.Prime := ⟨pr⟩
  have fm := Nat.fib_pos.mpr hm
  have fn := Nat.fib_pos.mpr (Nat.mul_pos hm hk)
  have ek := (padicValNat_dvd_iff_le fn.ne').mp power
  rw [padicValNat_dvd_iff_le (by positivity : Nat.fib m * (2*k) ≠ 0),
      padicValNat.mul fm.ne' (by positivity), padicValNat.mul (by decide : 2≠0) hk.ne']
  by_cases two : p=2
  · subst p
    rw [padicValNat_self]
    have one : 1 ≤ padicValNat 2 (Nat.fib m) :=
      (padicValNat_dvd_iff_le fm.ne').mp (by simpa using hit : 2^1 ∣ Nat.fib m)
    rw [fib_two_valuation _ (Nat.mul_pos hm hk)] at ek
    by_cases six : 6 ∣ m*k
    · simp only [ite_eq_left six, padicValNat.mul hm.ne' hk.ne'] at ek
      by_cases even : 2 ∣ m
      · have three : 3 ∣ m := by
          by_contra h
          rw [fib_two_valuation _ hm,ite_eq_right (by omega : ¬6 ∣ m),ite_eq_right h] at one
          omega
        rw [fib_two_valuation _ hm,ite_eq_left (by omega : 6 ∣ m)]
        omega
      · rw [padicValNat.eq_zero_of_not_dvd even] at ek
        omega
    · simp only [ite_eq_right six] at ek
      split at ek <;> omega
  · have odd : 2<p := by have := pr.two_le; omega
    rw [fib_odd_prime_lte pr odd hm hk hit] at ek
    omega

/-- Any common multiple of the prime-cofactor terms bounds F_n when no prime first appears. -/
theorem primitive_cut_obstruction {n D : ℕ} (hn : 0<n)
    (cuts : ∀ k q, q.Prime → n=k*q → Nat.fib k ∣ D)
    (absent : ¬∃ p, p.Prime ∧ FirstZeroIndex p n) : Nat.fib n ∣ D*(2*n) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e pr power
  cases e with
  | zero => simp
  | succ e =>
    have hit : p ∣ Nat.fib n := dvd_trans (by rw [pow_succ]; exact dvd_mul_left ..) power
    obtain ⟨k,q,prime,eq,old⟩ : ∃ k q, q.Prime ∧ n=k*q ∧ p ∣ Nat.fib k := by
      by_contra! all
      exact absent ⟨p,pr,(rank_prime_factor_test hn).mpr ⟨hit,all⟩⟩
    have hk : 0 < k := by by_contra! h; simp_all
    have bound := old_prime_power_lift pr hk prime.pos old (eq ▸ power)
    exact dvd_trans bound (Nat.mul_dvd_mul (cuts k q prime eq)
      (Nat.mul_dvd_mul_left 2 (eq ▸ dvd_mul_left q k)))

theorem primitive_cut_growth {n D : ℕ} (hn : 0<n) (hd : 0<D)
    (cuts : ∀ k q, q.Prime → n=k*q → Nat.fib k ∣ D) (growth : D*(2*n)<Nat.fib n) :
    ∃ p, p.Prime ∧ FirstZeroIndex p n := by
  by_contra absent
  exact growth.not_ge (Nat.le_of_dvd (by positivity) (primitive_cut_obstruction hn cuts absent))

private theorem fib_product_bound (a b : ℕ) : Nat.fib a * Nat.fib b ≤ Nat.fib (a+b) := by
  cases b with
  | zero => simp
  | succ b =>
    rw [show a+(b+1)=a+b+1 by omega,Nat.fib_add]
    exact le_trans (Nat.mul_le_mul_right _ Nat.fib_le_fib_succ) (Nat.le_add_left ..)

private theorem fib_linear_lower {t : ℕ} (ht : 16≤t) : 12*t+12<Nat.fib t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have grow := Nat.fib_mono (show 15 ≤ t-1 by omega)
    have : 12 ≤ Nat.fib 15 := by decide
    rw [Nat.fib_add_one (by omega : t≠0)]
    omega

/-- Covers any two positive cuts with total index at most five sixths of the target. -/
theorem two_cut_size_bound {n a b : ℕ} (large : 96≤n) (ha : 0<a) (hb : 0<b)
    (space : a+b+n/6≤n) : Nat.fib a*Nat.fib b*(2*n)<Nat.fib n := by
  have gap := fib_linear_lower (show 16≤n/6 by omega)
  have grown : 2*n<Nat.fib (n/6) := by omega
  calc
    _ < Nat.fib a*Nat.fib b*Nat.fib (n/6) :=
      Nat.mul_lt_mul_of_pos_left grown (Nat.mul_pos (Nat.fib_pos.mpr ha) (Nat.fib_pos.mpr hb))
    _ ≤ Nat.fib (a+b)*Nat.fib (n/6) := Nat.mul_le_mul_right _ (fib_product_bound a b)
    _ ≤ Nat.fib (a+b+n/6) := fib_product_bound _ _
    _ ≤ Nat.fib n := Nat.fib_mono space

/-- Carmichael's conclusion for indices supported on two distinct primes. -/
theorem two_prime_support_primitive {n p q : ℕ} (hn : 12<n) (pp : p.Prime) (pq : q.Prime)
    (lt : p<q) (dp : p ∣ n) (dq : q ∣ n)
    (support : ∀ s, s.Prime → s ∣ n → s=p ∨ s=q) : ∃ s, s.Prime ∧ FirstZeroIndex s n := by
  by_cases small : n≤256
  · exact (primitive_divisors_through_256 (by omega) small).mpr (by omega)
  have hp := pp.two_le
  have hq : 3≤q := by omega
  have a := Nat.div_pos (Nat.le_of_dvd (by omega) dp) pp.pos
  have b := Nat.div_pos (Nat.le_of_dvd (by omega) dq) pq.pos
  apply primitive_cut_growth (D:=Nat.fib (n/p)*Nat.fib (n/q)) (by omega)
    (Nat.mul_pos (Nat.fib_pos.mpr a) (Nat.fib_pos.mpr b))
  · intro k s prime eq
    have sk : s ∣ n := eq ▸ dvd_mul_left s k
    rcases support s prime sk with rfl|rfl
    · rw [eq, Nat.mul_div_cancel _ prime.pos]; exact dvd_mul_right ..
    · rw [eq, Nat.mul_div_cancel _ prime.pos]; exact dvd_mul_left ..
  · apply two_cut_size_bound (by omega) a b
    have ap := Nat.div_le_div_left (a:=n) hp (by decide)
    have bq := Nat.div_le_div_left (a:=n) hq (by decide)
    omega

theorem two_prime_power_product_primitive {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (lt : p<q) (a b : ℕ) (hn : 12<p^(a+1)*q^(b+1)) :
    ∃ s, s.Prime ∧ FirstZeroIndex s (p^(a+1)*q^(b+1)) := by
  apply two_prime_support_primitive hn pp pq lt
  · exact dvd_mul_of_dvd_left (by rw [pow_succ]; exact dvd_mul_left ..) _
  · exact dvd_mul_of_dvd_right (by rw [pow_succ]; exact dvd_mul_left ..) _
  · intro s prime div
    rcases prime.dvd_mul.mp div with left|right
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime pp).mp (prime.dvd_of_dvd_pow left))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq prime pq).mp (prime.dvd_of_dvd_pow right))

/-- The cofactor quotient certifies existence whenever it fails to divide twice the index. -/
theorem primitive_quotient_certificate {n D Q : ℕ} (hn : 0<n) (hd : 0<D)
    (cuts : ∀ k q, q.Prime → n=k*q → Nat.fib k ∣ D) (factor : Nat.fib n=D*Q)
    (test : ¬Q ∣ 2*n) : ∃ p, p.Prime ∧ FirstZeroIndex p n := by
  by_contra absent
  have bound := primitive_cut_obstruction hn cuts absent
  rw [factor, Nat.mul_dvd_mul_iff_left hd] at bound
  exact test bound

/-- Least common multiple of the first t positive-index terms. -/
def prefixLcm (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => (prefixLcm u t).lcm (u (t+1))

def lcmFactor (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  u k / (u k).gcd (prefixLcm u (k-1))

def divisorFactorProduct (u : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => divisorFactorProduct u n t * (if t+1 ∣ n then lcmFactor u (t+1) else 1)

private theorem prefix_pos {u : ℕ → ℕ} (pos : ∀ i, 0 < i → 0 < u i) (t : ℕ) :
    0 < prefixLcm u t := by
  induction t with
  | zero => simp [prefixLcm]
  | succ t ih => exact Nat.lcm_pos ih (pos _ (by omega))

theorem prefix_lcm_multiple {u : ℕ → ℕ} {i t : ℕ} (hi : 0 < i) (le : i≤t) : u i ∣ prefixLcm u t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : i=t+1
    · subst i; exact Nat.dvd_lcm_right ..
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left ..)

private theorem lcm_expand (a b : ℕ) : a.lcm b=a*(b/b.gcd a) := by
  rw [Nat.lcm_eq_mul_div,Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),Nat.gcd_comm]

private theorem gcd_over_lcm {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a.gcd (b.lcm c)=(a.gcd b).lcm (a.gcd c) := by
  have ab := Nat.gcd_pos_of_pos_left b ha
  have ac := Nat.gcd_pos_of_pos_left c ha
  have bc := Nat.lcm_pos hb hc
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ ha).ne' (Nat.lcm_pos ab ac).ne'
  intro p
  simp only [Nat.factorization_gcd ha.ne' bc.ne',Nat.factorization_lcm hb.ne' hc.ne',
    Nat.factorization_lcm ab.ne' ac.ne',Nat.factorization_gcd ha.ne' hb.ne',
    Nat.factorization_gcd ha.ne' hc.ne',Finsupp.inf_apply,Finsupp.sup_apply,inf_sup_left]

theorem lcm_factor_step (u : ℕ → ℕ) (t : ℕ) :
    prefixLcm u (t+1)=prefixLcm u t*lcmFactor u (t+1) := by
  simp only [prefixLcm,lcmFactor,Nat.add_sub_cancel,lcm_expand]

/-- How the gcd with a fixed term changes when one more term enters the prefix. -/
theorem strong_divisibility_factor_step {u : ℕ → ℕ} (pos : ∀ i, 0 < i → 0 < u i)
    (strong : ∀ i j, 0 < i → 0 < j → (u i).gcd (u j)=u (i.gcd j))
    {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (u n).gcd (prefixLcm u (t+1)) =
      (u n).gcd (prefixLcm u t) * (if t+1 ∣ n then lcmFactor u (t+1) else 1) := by
  have ht : 0 < t+1 := by omega
  rw [prefixLcm,gcd_over_lcm (pos n hn) (prefix_pos pos t) (pos _ ht)]
  split
  · next div =>
      have eq : (u n).gcd (u (t+1))=u (t+1) := by rw [strong n _ hn ht,Nat.gcd_eq_right div]
      rw [eq,lcm_expand]
      unfold lcmFactor
      rw [Nat.add_sub_cancel,←Nat.gcd_assoc,Nat.gcd_comm (u (t+1)) (u n),eq]
  · next miss =>
      have le := Nat.le_of_dvd ht (Nat.gcd_dvd_right n (t+1))
      have lt : n.gcd (t+1) ≤ t := by
        have ne : n.gcd (t+1) ≠ t+1 := fun e => miss (e ▸ Nat.gcd_dvd_left ..)
        omega
      have gpos := Nat.gcd_pos_of_pos_left (t+1) hn
      have earlier := prefix_lcm_multiple (u:=u) gpos lt
      rw [← strong n _ hn ht] at earlier
      rw [Nat.mul_one,Nat.lcm_eq_left (Nat.dvd_gcd (Nat.gcd_dvd_left ..) earlier)]

theorem strong_divisibility_prefix_product {u : ℕ → ℕ} (pos : ∀ i, 0 < i → 0 < u i)
    (strong : ∀ i j, 0 < i → 0 < j → (u i).gcd (u j)=u (i.gcd j))
    {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (u n).gcd (prefixLcm u t)=divisorFactorProduct u n t := by
  induction t with
  | zero => simp [prefixLcm,divisorFactorProduct]
  | succ t ih => rw [strong_divisibility_factor_step pos strong hn,ih,divisorFactorProduct]

theorem strong_divisibility_factorization {u : ℕ → ℕ} (pos : ∀ i, 0 < i → 0 < u i)
    (strong : ∀ i j, 0 < i → 0 < j → (u i).gcd (u j)=u (i.gcd j))
    {n : ℕ} (hn : 0 < n) : u n = divisorFactorProduct u n n := by
  simpa only [Nat.gcd_eq_left (prefix_lcm_multiple hn le_rfl)] using
    strong_divisibility_prefix_product pos strong hn n

theorem fib_lcm_factorization {n : ℕ} (hn : 0 < n) :
    Nat.fib n = divisorFactorProduct Nat.fib n n :=
  strong_divisibility_factorization (fun _ h => Nat.fib_pos.mpr h) (fun i j _ _ => fib_gcd i j) hn

theorem fib_cofactor_lcm_spec {n : ℕ} (hn : 0 < n) (D : ℕ) :
    (Nat.fib n).gcd (prefixLcm Nat.fib (n-1)) ∣ D ↔
      ∀ k q, q.Prime → n=k*q → Nat.fib k ∣ D := by
  constructor
  · intro bound k q prime eq
    have hk : 0 < k := by by_contra! h; simp_all
    have lt : k<n := eq ▸ (by simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt hk)
    exact dvd_trans (Nat.dvd_gcd (fib_dvd_of_index _ _ ⟨q,eq⟩)
      (prefix_lcm_multiple hk (by omega))) bound
  · intro cuts
    have upto (t : ℕ) (lt : t<n) : (Nat.fib n).gcd (prefixLcm Nat.fib t) ∣ D := by
      induction t with
      | zero => simp [prefixLcm]
      | succ t ih =>
        have pos := fun i (h : 0 < i) => Nat.fib_pos.mpr h
        rw [prefixLcm,gcd_over_lcm (pos n hn) (prefix_pos pos t) (pos (t+1) (by omega))]
        apply Nat.lcm_dvd (ih (by omega))
        let g := (Nat.fib n).gcd (Nat.fib (t+1))
        by_contra miss
        have first : FirstZeroIndex g n := (rank_prime_factor_test hn).mpr ⟨Nat.gcd_dvd_left ..,by
          intro k q pr eq old
          exact miss (dvd_trans old (cuts k q pr eq))⟩
        exact lt.not_ge (first.2.2 (t+1) (by omega) (Nat.gcd_dvd_right ..))
    exact upto _ (by omega)

theorem fib_lcm_factor_certificate {n : ℕ} (hn : 0 < n)
    (test : ¬ lcmFactor Nat.fib n ∣ 2*n) : ∃ p, p.Prime ∧ FirstZeroIndex p n := by
  let d := (Nat.fib n).gcd (prefixLcm Nat.fib (n-1))
  have pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.fib_pos.mpr hn)
  apply primitive_quotient_certificate (D:=d) hn pos ((fib_cofactor_lcm_spec hn d).mp (dvd_refl _)) _ test
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm

private theorem divisor_factor_finset (u : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (t : ℕ) :
    divisorFactorProduct u n t = ∏ i ∈ n.divisors.filter (· ≤ t), lcmFactor u i := by
  induction t with
  | zero =>
    have empty : n.divisors.filter (· ≤ 0) = ∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      intro ⟨mem,le⟩
      have := Nat.pos_of_mem_divisors mem
      omega
    rw [empty,Finset.prod_empty]; rfl
  | succ t ih =>
    rw [divisorFactorProduct,ih]
    by_cases hit : t+1 ∣ n
    · have split : n.divisors.filter (· ≤ t+1) = insert (t+1) (n.divisors.filter (· ≤ t)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert,Nat.mem_divisors]
        constructor
        · rintro ⟨mem,le⟩
          by_cases eq : i=t+1
          · exact Or.inl eq
          · exact Or.inr ⟨mem,by omega⟩
        · rintro (rfl|⟨h,le⟩)
          · exact ⟨⟨hit,hn.ne'⟩,le_rfl⟩
          · exact ⟨h,by omega⟩
      rw [split,Finset.prod_insert (by simp),ite_eq_left hit,Nat.mul_comm]
    · have same : n.divisors.filter (· ≤ t+1) = n.divisors.filter (· ≤ t) := by
        ext i
        simp only [Finset.mem_filter,Nat.mem_divisors]
        constructor
        · rintro ⟨mem,le⟩
          exact ⟨mem,by have : i≠t+1 := fun eq => hit (eq ▸ mem.1); omega⟩
        · rintro ⟨mem,le⟩; exact ⟨mem,by omega⟩
      simp [same,hit]

/-- Multiplicative Möbius inversion recovers a natural-valued divisor factor. -/
theorem divisor_product_moebius {u f : ℕ → ℕ} (pos : ∀ i, 0 < i → 0 < u i)
    (factor : ∀ i, 0 < i → u i = ∏ d ∈ i.divisors, f d) {n : ℕ} (hn : 0<n) :
    (∏ x ∈ n.divisorsAntidiagonal, (u x.2 : ℚ) ^ (ArithmeticFunction.moebius x.1 : ℤ)) =
      (f n : ℚ) := by
  apply (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f:=fun i => (f i : ℚ)) (g:=fun i => (u i : ℚ)) ?_ ?_).mp _ n hn
  · intro i hi
    have nonzero := (pos i hi).ne'
    rw [factor i hi] at nonzero
    exact_mod_cast Finset.prod_ne_zero_iff.mp nonzero i (Nat.mem_divisors.mpr ⟨dvd_refl _,hi.ne'⟩)
  · intro i hi; exact_mod_cast (pos i hi).ne'
  · intro i hi; exact_mod_cast (factor i hi).symm

theorem strong_divisibility_factor_moebius {u : ℕ → ℕ} (pos : ∀ i, 0 < i → 0 < u i)
    (strong : ∀ i j, 0 < i → 0 < j → (u i).gcd (u j)=u (i.gcd j)) {n : ℕ} (hn : 0<n) :
    (∏ x ∈ n.divisorsAntidiagonal, (u x.2 : ℚ) ^ (ArithmeticFunction.moebius x.1 : ℤ)) =
      (lcmFactor u n : ℚ) := by
  apply divisor_product_moebius pos _ hn
  intro i hi
  have full := strong_divisibility_factorization pos strong hi
  rwa [divisor_factor_finset u hi, Finset.filter_true_of_mem (fun j hj => Nat.le_of_dvd hi (Nat.dvd_of_mem_divisors hj))] at full

theorem fib_lcm_factor_moebius {n : ℕ} (hn : 0<n) :
    (∏ x ∈ n.divisorsAntidiagonal, (Nat.fib x.2 : ℚ) ^ (ArithmeticFunction.moebius x.1 : ℤ)) =
      (lcmFactor Nat.fib n : ℚ) :=
  strong_divisibility_factor_moebius (fun _ h => Nat.fib_pos.mpr h) (fun i j _ _ => fib_gcd i j) hn

theorem totient_divisor_sum {n : ℕ} (_hn : 0 < n) : ∑ d ∈ n.divisors, d.totient = n :=
  Nat.sum_totient n

theorem divisor_sum_moebius {u f : ℕ → ℕ}
    (factor : ∀ i, 0 < i → u i = ∑ d ∈ i.divisors, f d) {n : ℕ} (hn : 0 < n) :
    (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * u x.2) = f n := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=fun i => (f i : ℤ)) (g:=fun i => (u i : ℤ))).mp _ n hn
  intro i hi; exact_mod_cast (factor i hi).symm

theorem totient_moebius_sum {n : ℕ} (hn : 0 < n) :
    (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * x.2) = n.totient :=
  divisor_sum_moebius (u:=id) (f:=Nat.totient) (fun i _ => (Nat.sum_totient i).symm) hn

open scoped goldenRatio

private theorem binet_factor (k : ℕ) :
    (Nat.fib k : ℝ) = (φ ^ k / Real.sqrt 5) * (1 - (ψ / φ) ^ k) := by
  rw [Real.coe_fib_eq, div_pow ψ φ k]
  have alg (a b c : ℝ) (ha : a≠0) (hc : c≠0) :
      (a-b)/c = (a/c)*(1-b/a) := by field_simp
  exact alg (φ^k) (ψ^k) (Real.sqrt 5) (pow_ne_zero _ Real.goldenRatio_ne_zero) (by positivity)

/-- Extract the leading power of the golden ratio from the Fibonacci Möbius product. -/
theorem fib_lcm_factor_binet {n : ℕ} (hn : 1<n) :
    (lcmFactor Nat.fib n : ℝ) = φ ^ n.totient *
      ∏ k ∈ n.divisors, (1 - (ψ / φ) ^ k) ^ ArithmeticFunction.moebius (n/k) := by
  let f := fun k : ℕ => φ ^ k.totient / (if k=1 then Real.sqrt 5 else 1)
  have products (k : ℕ) (hk : 0<k) : ∏ i ∈ k.divisors, f i = φ ^ k / Real.sqrt 5 := by
    simp only [f, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    rw [Finset.prod_ite_eq' _ 1 (fun _ => Real.sqrt 5), ite_eq_left (Nat.one_mem_divisors.mpr hk.ne')]
  have lead := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
      (f:=f) (g:=fun k => φ ^ k / Real.sqrt 5)
      (by intro i hi; dsimp [f]; split <;> positivity)
      (by intro i hi; positivity)).mp products n (by omega)
  have lead' : (∏ x ∈ n.divisorsAntidiagonal,
      (φ ^ x.2 / Real.sqrt 5) ^ ArithmeticFunction.moebius x.1) = φ ^ n.totient := by
    simpa [f, show n≠1 by omega] using lead
  have eq := congrArg (fun q : ℚ => (q : ℝ)) (fib_lcm_factor_moebius (n:=n) (by omega))
  push_cast at eq
  rw [← eq]
  simp_rw [binet_factor, mul_zpow]
  rw [Finset.prod_mul_distrib,lead',Nat.prod_divisorsAntidiagonal' (fun i k =>
      (1 - (ψ / φ) ^ k) ^ ArithmeticFunction.moebius i)]

private theorem binet_correction_bound (k d : ℕ) (hk : 0<k) :
    1 - (2/5 : ℝ)^k ≤ (1 - (ψ / φ)^k) ^ ArithmeticFunction.moebius d := by
  have hp := Real.goldenRatio_pos
  have upper : φ ≤ 5/3 := by
    by_contra! h
    nlinarith [Real.goldenRatio_sq, mul_pos (sub_pos.mpr h) (show 0<φ+2/3 by linarith)]
  have ratio : |ψ/φ| ≤ (2/5 : ℝ) := by
    rw [abs_div, abs_of_neg Real.goldenConj_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith [Real.goldenRatio_add_goldenConj]
  have absolute : |(ψ/φ)^k| ≤ (2/5:ℝ)^k := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ratio k
  obtain ⟨lo,hi⟩ := abs_le.mp absolute
  have small : (2/5:ℝ)^k<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have nonneg : 0≤(2/5:ℝ)^k := by positivity
  rcases ArithmeticFunction.moebius_eq_or d with z|z|z
  · rw [z,zpow_zero]; linarith
  · rw [z,zpow_one]; linarith
  · rw [z,zpow_neg_one, ← one_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr lo)
      (show 0≤1-(2/5:ℝ)^k by linarith), sq_nonneg ((2/5:ℝ)^k)]

private theorem product_error_bound (s : Finset ℕ) :
    1 - ∑ k ∈ s, (2/5 : ℝ)^k ≤ ∏ k ∈ s, (1-(2/5:ℝ)^k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s fresh ih =>
    rw [Finset.sum_insert fresh, Finset.prod_insert fresh]
    have le : (2/5:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have pos : 0≤ ∑ i ∈ s, (2/5:ℝ)^i := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr le),
      mul_nonneg pos (show 0≤(2/5:ℝ)^k by positivity)]

/-- A support-independent lower bound for the cofactor quotient. -/
theorem fib_lcm_factor_growth {n : ℕ} (hn : 1<n) :
    φ ^ n.totient / 3 ≤ (lcmFactor Nat.fib n : ℝ) := by
  have subset : n.divisors ⊆ Finset.Ico 1 (n+1) := by
    intro i hi
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hi,
      Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hi))⟩
  have sumBound := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => (2/5:ℝ)^k) subset
    (fun i _ _ => by positivity)
  rw [Finset.sum_Ico_eq_sum_range] at sumBound
  simp only [Nat.add_sub_cancel, pow_add, pow_one, ← Finset.mul_sum] at sumBound
  have geom := geom_sum_mul_neg (2/5:ℝ) n
  have err := product_error_bound n.divisors
  have lower : 1/3 ≤ ∏ k ∈ n.divisors, (1-(2/5:ℝ)^k) := by
    nlinarith [show 0≤(2/5:ℝ)^n by positivity]
  have cmp := Finset.prod_le_prod₀ (s:=n.divisors)
    (f:=fun k => 1-(2/5:ℝ)^k) (g:=fun k => (1-(ψ/φ)^k)^ArithmeticFunction.moebius (n/k))
    (fun k _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    (fun k hk => binet_correction_bound k (n/k) (Nat.pos_of_mem_divisors hk))
  rw [fib_lcm_factor_binet hn, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg Real.goldenRatio_pos.le _)
  simpa only [one_div] using lower.trans cmp

private def totientWeight (p w n : ℕ) := if p ∣ n then w else 1

private theorem weight_coprime {a b p : ℕ} (cp : a.Coprime b) (pr : p.Prime) (w : ℕ) :
    totientWeight p w (a*b) = totientWeight p w a * totientWeight p w b := by
  have disj : ¬(p ∣ a ∧ p ∣ b) := by
    rintro ⟨ha,hb⟩
    have h := Nat.dvd_gcd ha hb
    rw [Nat.coprime_iff_gcd_eq_one.mp cp] at h
    exact pr.not_dvd_one h
  simp only [totientWeight,pr.dvd_mul]
  split_ifs <;> simp_all

/-- A uniform totient estimate. Only the prime powers of 2 and 3 need correction factors. -/
theorem totient_cubic_bound (n : ℕ) : n^2 ≤ 8*n.totient^3 := by
  have bound (k : ℕ) : k^2 ≤ (totientWeight 2 4 k * totientWeight 3 2 k) * k.totient^3 := by
    induction k using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one => norm_num [totientWeight]
    | prime_pow p k hp hk =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Nat.totient_prime_pow_succ hp]
      let c := totientWeight 2 4 (p^(j+1)) * totientWeight 3 2 (p^(j+1))
      have seed : p^2 ≤ c*(p-1)^3 := by
        by_cases two : p=2
        · subst p
          simp [c,totientWeight]; split <;> decide
        by_cases three : p=3
        · subst p
          simp [c,totientWeight]; split <;> decide
        have big : 4≤p := by have := hp.two_le; omega
        have raw : p^2 ≤ (p-1)^3 := by
          obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le big
          simp only [show 4+z-1=3+z by omega]
          ring_nf
          omega
        apply raw.trans
        have cp : 1≤c := by dsimp [c,totientWeight]; split_ifs <;> decide
        simpa using Nat.mul_le_mul_right ((p-1)^3) cp
      have grow : (p^j)^2 ≤ (p^j)^3 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hp.pos) (by decide)
      have h := Nat.mul_le_mul grow seed
      change (p^(j+1))^2 ≤ c * (p^j*(p-1))^3
      calc
        _ = (p^j)^2 * p^2 := by ring
        _ ≤ _ := h
        _ = _ := by ring
    | coprime a b ha hb cp ia ib =>
      rw [weight_coprime cp Nat.prime_two,weight_coprime cp Nat.prime_three,Nat.totient_mul cp,mul_pow]
      apply (Nat.mul_le_mul ia ib).trans_eq
      ring
  apply (bound n).trans
  dsimp [totientWeight]
  split_ifs <;> omega

theorem totient_prime_step {p : ℕ} (pp : p.Prime) (m : ℕ) :
    (p*m).totient = (if p ∣ m then p else p-1) * m.totient := by
  split_ifs with hit
  · exact Nat.totient_mul_of_prime_of_dvd pp hit
  · exact Nat.totient_mul_of_prime_of_not_dvd pp hit

theorem totient_growth_cutoff {n : ℕ} (hn : 256<n) :
    20≤n.totient ∧ n≤n.totient^2 := by
  let k := n.totient
  have sq : n^2 ≤ 8*k^3 := totient_cubic_bound n
  have hk : 20≤k := by
    by_contra! low
    have h := Nat.pow_le_pow_left (show k≤19 by omega) 3
    have h' := Nat.pow_le_pow_left (show 257≤n by omega) 2
    norm_num at h h'
    omega
  have upper : n≤k^2 := by
    have h : 8*k^3 ≤ (k^2)^2 := by
      have v := Nat.mul_le_mul_right (k^3) (show 8≤k by omega)
      convert v using 1; ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (sq.trans h)
  exact ⟨hk,upper⟩

theorem totient_exponential_threshold {n : ℕ} (hn : 256<n) :
    6*n*2^n.totient < 3^n.totient := by
  obtain ⟨hk,upper⟩ := totient_growth_cutoff hn
  have exp (k : ℕ) (h : 20≤k) : 6*k^2*2^k<3^k := by
    induction k, h using Nat.le_induction with
    | base => norm_num
    | succ k h ih =>
      have shape : 2*(k+1)^2 ≤ 3*k^2 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
        ring_nf
        omega
      calc
        6*(k+1)^2*2^(k+1) = (2*(k+1)^2)*(6*2^k) := by ring
        _ ≤ (3*k^2)*(6*2^k) := Nat.mul_le_mul_right _ shape
        _ = 3*(6*k^2*2^k) := by ring
        _ < 3*3^k := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 3^(k+1) := by ring
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 upper)) (exp _ hk)

private theorem totient_growth_threshold {n : ℕ} (hn : 256<n) :
    2*(n:ℝ)<φ^n.totient/3 := by
  have large : (3/2:ℝ)≤φ := by
    by_contra! h
    nlinarith [Real.goldenRatio_sq, mul_pos (sub_pos.mpr h)
      (show 0<φ+1/2 by linarith [Real.goldenRatio_pos])]
  have integer : (6:ℝ)*n*2^n.totient<3^n.totient := by exact_mod_cast totient_exponential_threshold hn
  have rational : 2*(n:ℝ)<(3/2:ℝ)^n.totient/3 := by
    rw [div_pow, lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)]
    linarith
  have exp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) large n.totient
  linarith

/-- Beyond the finite base cases, the cofactor quotient itself exceeds twice the index. -/
theorem fib_lcm_factor_gt_double {n : ℕ} (hn : 256<n) :
    2*n < lcmFactor Nat.fib n := by
  exact_mod_cast (totient_growth_threshold hn).trans_le (fib_lcm_factor_growth (n:=n) (by omega))

/-- Carmichael's primitive-divisor theorem for the Fibonacci sequence. -/
theorem fibonacci_carmichael {n : ℕ} (hn : 12<n) :
    ∃ p, p.Prime ∧ FirstZeroIndex p n := by
  by_cases small : n≤256
  · exact (primitive_divisors_through_256 (by omega) small).mpr (by omega)
  · apply fib_lcm_factor_certificate (by omega)
    intro divides
    exact (fib_lcm_factor_gt_double (by omega : 256<n)).not_ge (Nat.le_of_dvd (by omega) divides)

/-- Exact exceptional indices for positive-index Fibonacci primitive prime divisors. -/
theorem fibonacci_primitive_iff {n : ℕ} (hn : 0<n) :
    (∃ p, p.Prime ∧ FirstZeroIndex p n) ↔ n≠1 ∧ n≠2 ∧ n≠6 ∧ n≠12 := by
  by_cases small : n≤12
  · exact primitive_divisors_through_256 hn (by omega)
  · exact iff_of_true (fibonacci_carmichael (by omega)) (by omega)

/-- The prime-cofactor sieve returns one at exactly four positive indices. -/
theorem primitive_sieve_exceptions {n : ℕ} {ks : List ℕ} (hn : 0<n) (cuts : PrimeCuts n ks) :
    fibSieve ks (Nat.fib n) = 1 ↔ n=1 ∨ n=2 ∨ n=6 ∨ n=12 := by
  rw [← proper_divisor_sieve_agrees hn cuts]
  have spec := (proper_divisor_sieve_detects hn).trans (fibonacci_primitive_iff hn)
  omega

/-- First occurrence at a positive Lucas index, counting the initial term L₀ = 2. -/
def FirstLucasIndex (p n : ℕ) : Prop :=
  0 < n ∧ p ∣ lucas n ∧ ∀ k, k < n → ¬p ∣ lucas k

/-- First occurrence when the list of Lucas numbers starts at L₁ = 1. -/
def FirstPositiveLucasIndex (p n : ℕ) : Prop :=
  0 < n ∧ p ∣ lucas n ∧ ∀ k, 0 < k → k < n → ¬p ∣ lucas k

theorem lucas_hit_from_rank {p r : ℕ} (pp : p.Prime) (odd : ¬p ∣ 2)
    (first : FirstZeroIndex p r) (m : ℕ) :
    p ∣ lucas m ↔ r ∣ 2*m ∧ ¬r ∣ m := by
  rw [← fib_rank_test first, ← fib_rank_test first, fib_double_lucas]
  constructor
  · intro h
    refine ⟨dvd_mul_of_dvd_right h _, fun f => odd ?_⟩
    have g := Nat.dvd_gcd f h
    rw [fib_lucas_gcd] at g
    exact dvd_trans g (Nat.gcd_dvd_right ..)
  · exact fun ⟨h,f⟩ => (pp.dvd_mul.mp h).resolve_left f

theorem lucas_primitive_rank {p n : ℕ} (pp : p.Prime) (hn : 0<n) :
    FirstLucasIndex p n ↔ FirstZeroIndex p (2*n) := by
  constructor
  · rintro ⟨_,hit,early⟩
    have odd : ¬p ∣ 2 := early 0 hn
    have double : p ∣ Nat.fib (2*n) := by rw [fib_double_lucas]; exact dvd_mul_of_dvd_right hit _
    have ex : ∃ r, 0<r ∧ p ∣ Nat.fib r := ⟨2*n, by omega, double⟩
    let r := Nat.find ex
    have first : FirstZeroIndex p r := ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,
      fun k hk h => Nat.find_min' ex ⟨hk,h⟩⟩
    obtain ⟨div,miss⟩ := (lucas_hit_from_rank pp odd first n).mp hit
    have even : 2 ∣ r := by
      by_contra no
      exact miss ((Nat.prime_two.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_left div)
    obtain ⟨t,eq⟩ := even
    have rt : 0<t := by have := first.1; omega
    have tn : t ∣ n := by simpa [eq, Nat.mul_dvd_mul_iff_left (by decide : 0<2)] using div
    have lt : ¬r ∣ t := fun h => by have := Nat.le_of_dvd rt h; omega
    have hit_t := (lucas_hit_from_rank pp odd first t).mpr ⟨eq ▸ dvd_refl _, lt⟩
    have le := Nat.le_of_dvd hn tn
    have same : t=n := by by_contra! ne; exact early t (by omega) hit_t
    simpa [eq,same] using first
  · intro first
    have no : ¬p ∣ Nat.fib n := fun h => by have := first.2.2 n hn h; omega
    have h := first.2.1
    rw [fib_double_lucas] at h
    refine ⟨hn,(pp.dvd_mul.mp h).resolve_left no,?_⟩
    intro k lt hit
    by_cases zero : k=0
    · subst k
      have f : p ∣ Nat.fib 3 := hit
      have impossible : 2 ∣ 3 := dvd_trans (dvd_mul_right 2 n) ((fib_rank_test first 3).mp f)
      omega
    · have f : p ∣ Nat.fib (2*k) := by rw [fib_double_lucas]; exact dvd_mul_of_dvd_right hit _
      have := first.2.2 (2*k) (by omega) f
      omega

theorem lucas_positive_primitive_rank {p n : ℕ} (pp : p.Prime) (hn : 0<n) :
    FirstPositiveLucasIndex p n ↔ FirstZeroIndex p (2*n) ∨ (p=2 ∧ n=3) := by
  rw [← lucas_primitive_rank pp hn]
  constructor
  · rintro ⟨_,hit,early⟩
    by_cases two : p=2
    · subst p
      have le := Nat.le_of_dvd hn ((lucas_even_iff n).mp hit)
      have top : ¬3<n := fun lt => early 3 (by decide) lt ((lucas_even_iff 3).mpr (dvd_refl _))
      exact Or.inr ⟨rfl,by omega⟩
    · left
      refine ⟨hn,hit,fun k lt h => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl|pos
      · exact two ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
      · exact early k pos lt h
  · rintro (⟨_,hit,early⟩ | ⟨rfl,rfl⟩)
    · exact ⟨hn,hit,fun k _ => early k⟩
    · exact ⟨by decide,by decide,fun k hk lt hit => by have := (lucas_even_iff k).mp hit; omega⟩

theorem lucas_primitive_part_divides {n : ℕ} (hn : 0<n) :
    primitivePart (2*n) ∣ lucas n := by
  obtain ⟨hit,clean⟩ := (proper_divisor_sieve_spec (by omega : 0<2*n) _).mp (dvd_refl _)
  rw [fib_double_lucas] at hit
  exact (clean n hn (by omega)).dvd_of_dvd_mul_left hit

theorem lucas_primitive_prime_powers {n p : ℕ} {ks : List ℕ} (hn : 0<n)
    (cuts : PrimeCuts (2*n) ks) (pp : p.Prime) (e : ℕ) :
    p^(e+1) ∣ fibSieve ks (Nat.fib (2*n)) ↔ p^(e+1) ∣ lucas n ∧ FirstLucasIndex p n := by
  have pos : 0<2*n := by omega
  rw [lucas_primitive_rank pp hn]
  constructor
  · intro h
    have d := h
    rw [← proper_divisor_sieve_agrees pos cuts] at d
    exact ⟨dvd_trans d (lucas_primitive_part_divides hn), ((primitive_part_prime_powers pos cuts pp e).mp h).2⟩
  · rintro ⟨h,first⟩
    apply (primitive_part_prime_powers pos cuts pp e).mpr
    exact ⟨fib_double_lucas n ▸ dvd_mul_of_dvd_right h _,first⟩

theorem lucas_primitive_iff {n : ℕ} (hn : 0<n) :
    (∃ p, p.Prime ∧ FirstLucasIndex p n) ↔ n≠1 ∧ n≠3 ∧ n≠6 := by
  have fib := fibonacci_primitive_iff (by omega : 0<2*n)
  constructor
  · rintro ⟨p,pp,h⟩
    have := fib.mp ⟨p,pp,(lucas_primitive_rank pp hn).mp h⟩
    omega
  · intro h
    obtain ⟨p,pp,f⟩ := fib.mpr (by omega)
    exact ⟨p,pp,(lucas_primitive_rank pp hn).mpr f⟩

theorem lucas_positive_primitive_iff {n : ℕ} (hn : 0<n) :
    (∃ p, p.Prime ∧ FirstPositiveLucasIndex p n) ↔ n≠1 ∧ n≠6 := by
  have fib := fibonacci_primitive_iff (by omega : 0<2*n)
  constructor
  · rintro ⟨p,pp,h⟩
    rcases (lucas_positive_primitive_rank pp hn).mp h with rank | ⟨_,three⟩
    · have := fib.mp ⟨p,pp,rank⟩; omega
    · omega
  · intro h
    by_cases three : n=3
    · exact ⟨2,Nat.prime_two,(lucas_positive_primitive_rank Nat.prime_two hn).mpr (Or.inr ⟨rfl,three⟩)⟩
    · obtain ⟨p,pp,f⟩ := fib.mpr (by omega)
      exact ⟨p,pp,(lucas_positive_primitive_rank pp hn).mpr (Or.inl f)⟩

/-- A finite product of local lower bounds, with denominators cleared. -/
theorem geometric_product_floor (a b : ℕ → ℕ) (n : ℕ)
    (localBound : ∀ k, 0 < k → k ≤ n → (5^k-2^k)*b k ≤ 5^k*a k) :
    (5^n+2*2^n)*(∏ k ∈ Finset.Icc 1 n, b k) ≤ 3*5^n*(∏ k ∈ Finset.Icc 1 n, a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun k hk hkn => localBound k hk (by omega))
    have next := localBound (n+1) (by omega) (by omega)
    have split (f : ℕ → ℕ) : (∏ k ∈ Finset.Icc 1 (n+1), f k) =
        (∏ k ∈ Finset.Icc 1 n, f k)*f (n+1) := by
      have eq : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [eq, Finset.prod_insert (by simp), mul_comm]
    rw [split,split,pow_succ,pow_succ]
    rw [pow_succ,pow_succ] at next
    have le : (2:ℕ)^n ≤ 5^n := Nat.pow_le_pow_left (by decide) _
    generalize hx : (5:ℕ)^n = x at *
    generalize hy : (2:ℕ)^n = y at *
    have hxpos : 0<x := hx ▸ Nat.pow_pos (by decide) (n:=n)
    have step : 5*x*(5*x+4*y) ≤ 5*(x+2*y)*(x*5-y*2) := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le le
      have sub : x*5-y*2=3*y+5*z := by omega
      rw [sub,hz]; nlinarith
    apply Nat.le_of_mul_le_mul_left (c:=5*x) _ (by positivity)
    nlinarith only [Nat.mul_le_mul_right ((∏ k ∈ Finset.Icc 1 n, b k)*b (n+1)) step,
      Nat.mul_le_mul_right (5*(x*5-y*2)*b (n+1)) prev,
      Nat.mul_le_mul_right (15*x*(∏ k ∈ Finset.Icc 1 n, a k)) next]

theorem signed_correction_product_floor (a b : ℕ → ℕ) (inverse : ℕ → Bool) (n : ℕ)
    (error : ∀ k, 0 < k → k ≤ n →
      (5^k-2^k)*b k ≤ 5^k*a k ∧ 5^k*a k ≤ (5^k+2^k)*b k) :
    (5^n+2*2^n)*(∏ k ∈ Finset.Icc 1 n, if inverse k then a k else b k) ≤
      3*5^n*(∏ k ∈ Finset.Icc 1 n, if inverse k then b k else a k) := by
  apply geometric_product_floor
  intro k hk hkn
  obtain ⟨lo,hi⟩ := error k hk hkn
  cases inverse k <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact lo
  · have le : (2:ℕ)^k ≤ 5^k := Nat.pow_le_pow_left (by decide) _
    have pos : 0 < (5:ℕ)^k := by positivity
    generalize hx : (5:ℕ)^k = x at *
    generalize hy : (2:ℕ)^k = y at *
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le le
    have sq : (x-y)*(x+y) ≤ x*x := by
      rw [show x-y=z by omega,hz]; nlinarith
    apply Nat.le_of_mul_le_mul_left (c:=x) _ pos
    nlinarith only [Nat.mul_le_mul_left (x-y) hi, Nat.mul_le_mul_right (b k) sq]

def binetDenominator (k : ℕ) := Nat.fib (2*k)+2*Nat.fib (2*k+1)

theorem binet_denominator_step (k : ℕ) :
    2*binetDenominator (k+1)=5*binetDenominator k+Nat.fib (2*k) := by
  unfold binetDenominator
  rw [show 2*(k+1)=2*k+2 by omega, Nat.fib_add_two (n:=2*k+1), Nat.fib_add_two (n:=2*k)]
  omega

theorem binet_denominator_growth (k : ℕ) : 2*5^k ≤ 2^k*binetDenominator k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_left 5 ih,
      congrArg (fun z => 2^k*z) (binet_denominator_step k),
      Nat.zero_le (2^k*Nat.fib (2*k))]

theorem binet_correction_product_floor (a b : ℕ → ℕ) (inverse : ℕ → Bool) (n : ℕ)
    (error : ∀ k, 0<k → k≤n →
      binetDenominator k*b k ≤ binetDenominator k*a k+2*b k ∧
      binetDenominator k*a k ≤ binetDenominator k*b k+2*b k) :
    (5^n+2*2^n)*(∏ k ∈ Finset.Icc 1 n, if inverse k then a k else b k) ≤
      3*5^n*(∏ k ∈ Finset.Icc 1 n, if inverse k then b k else a k) := by
  apply signed_correction_product_floor
  intro k hk hkn
  obtain ⟨lo,hi⟩ := error k hk hkn
  have growth := binet_denominator_growth k
  have pos : 0<binetDenominator k := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at growth
  have le : (2:ℕ)^k≤5^k := Nat.pow_le_pow_left (by decide) _
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le le
  have sub : 5^k-2^k=z := by omega
  constructor <;> apply Nat.le_of_mul_le_mul_left (c:=binetDenominator k) _ pos
  · rw [sub]
    nlinarith only [Nat.mul_le_mul_right (b k) growth,Nat.mul_le_mul_left (5^k) lo,
      congrArg (fun t => binetDenominator k*b k*t) hz]
  · nlinarith only [Nat.mul_le_mul_right (b k) growth,Nat.mul_le_mul_left (5^k) hi]

def binetLowerDenominator (k : ℕ) := 2*Nat.fib (2*k)+3*Nat.fib (2*k+1)

private theorem even_fib_norm (k : ℕ) :
    Nat.fib (2*k+1)^2=Nat.fib (2*k)*Nat.fib (2*k+1)+Nat.fib (2*k)^2+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, Nat.fib_add_two (n:=2*k+1), Nat.fib_add_two (n:=2*k)]
    nlinarith only [ih]

/-- Exact residuals of the reciprocal-root polynomial at two rational endpoints. -/
theorem binet_root_bracket (k : ℕ) :
    let f := Nat.fib (2*k)
    let l := lucas (2*k)
    let b := binetDenominator k
    let c := binetLowerDenominator k
    2*l*b=b^2+4+f^2 ∧ c^2+9=3*l*c+f^2 ∧ 2*c=3*b+f := by
  dsimp only [binetDenominator,binetLowerDenominator]
  have tr := lucas_trace (2*k)
  constructor
  · nlinarith only [even_fib_norm k,congrArg (·*Nat.fib (2*k)) tr,congrArg (·*Nat.fib (2*k+1)) tr]
  constructor
  · nlinarith only [even_fib_norm k,congrArg (·*Nat.fib (2*k)) tr,congrArg (·*Nat.fib (2*k+1)) tr]
  · omega

/-- The lcm of Fibonacci terms at the supplied indices. The empty lcm is one. -/
def fibListLcm : List ℕ → ℕ
  | [] => 1
  | m :: ms => (Nat.fib m).lcm (fibListLcm ms)

theorem fib_prime_power_rank_iff (n : ℕ) :
    (∃ p e : ℕ, p.Prime ∧ FirstZeroIndex (p^(e+1)) n) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨p,e,pr,rank⟩
    have pos := rank.1
    have hit := rank.2.1
    have big : 1<p^(e+1) := one_lt_pow₀ pr.one_lt (by omega)
    by_contra! h
    interval_cases n <;> simp_all
  · intro hn
    by_cases six : n=6
    · subst n; exact ⟨2,2,Nat.prime_two,by simpa using two_power_rank 2⟩
    by_cases twelve : n=12
    · subst n; exact ⟨2,3,Nat.prime_two,by simpa using two_power_rank 3⟩
    obtain ⟨p,pr,rank⟩ := (fibonacci_primitive_iff (n:=n) (by omega)).2 (by omega)
    exact ⟨p,0,pr,by simpa using rank⟩

private theorem cover_prime_power_lcm {p : ℕ} (pr : p.Prime) (e a b : ℕ) :
    p^e ∣ a.lcm b ↔ p^e ∣ a ∨ p^e ∣ b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  rw [pr.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
      pr.pow_dvd_iff_le_factorization ha,pr.pow_dvd_iff_le_factorization hb,
      Nat.factorization_lcm ha hb]
  exact le_max_iff

private theorem cover_prime_power_list {p : ℕ} (pr : p.Prime) (e : ℕ) (ms : List ℕ) :
    p^(e+1) ∣ fibListLcm ms ↔ ∃ m ∈ ms, p^(e+1) ∣ Nat.fib m := by
  induction ms with
  | nil =>
    simp [fibListLcm,pr.ne_one]
  | cons m ms ih => simp [fibListLcm,cover_prime_power_lcm pr,ih]

private theorem cover_member {m : ℕ} {ms : List ℕ} (hm : m ∈ ms) :
    Nat.fib m ∣ fibListLcm ms := by
  induction ms with
  | nil => simp at hm
  | cons k ks ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · exact Nat.dvd_lcm_left ..
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right ..)

private theorem cover_zero (ms : List ℕ) : fibListLcm ms=0 ↔ 0 ∈ ms := by
  induction ms with
  | nil => simp [fibListLcm]
  | cons m ms ih =>
    rw [List.mem_cons]
    change (Nat.fib m).lcm (fibListLcm ms)=0 ↔ 0=m ∨ 0 ∈ ms
    rw [Nat.lcm_eq_zero_iff,Nat.fib_eq_zero,ih]
    exact or_congr eq_comm Iff.rfl

theorem fib_dvd_list_lcm (n : ℕ) (ms : List ℕ) :
    Nat.fib n ∣ fibListLcm ms ↔ n=1 ∨ n=2 ∨ ∃ m ∈ ms, n ∣ m := by
  constructor
  · intro hit
    by_cases small : n=1 ∨ n=2
    · tauto
    right; right
    rcases eq_or_ne n 0 with rfl|pos
    · exact ⟨0,(cover_zero ms).mp (by simpa using hit),dvd_refl _⟩
    obtain ⟨p,e,pr,first⟩ := (fib_prime_power_rank_iff n).2 (by omega)
    obtain ⟨m,mem,div⟩ := (cover_prime_power_list pr e ms).mp (dvd_trans first.2.1 hit)
    exact ⟨m,mem,(fib_rank_test first m).mp div⟩
  · rintro (rfl|rfl|⟨m,mem,div⟩)
    · simp
    · simp
    · exact dvd_trans (fib_dvd_of_index n m div) (cover_member mem)

theorem fib_list_lcm_dvd_iff (xs ys : List ℕ) :
    fibListLcm xs ∣ fibListLcm ys ↔ ∀ n ∈ xs, n=1 ∨ n=2 ∨ ∃ m ∈ ys, n ∣ m := by
  induction xs with
  | nil => simp [fibListLcm]
  | cons n ns ih => simp [fibListLcm, Nat.lcm_dvd_iff, fib_dvd_list_lcm,ih]

theorem fib_list_lcm_redundant (n : ℕ) (ms : List ℕ) :
    fibListLcm (n::ms)=fibListLcm ms ↔ n=1 ∨ n=2 ∨ ∃ m ∈ ms, n ∣ m := by
  rw [← fib_dvd_list_lcm]
  constructor
  · intro h; exact h ▸ (cover_member (List.mem_cons_self (a:=n) (l:=ms)))
  · exact Nat.lcm_eq_right

private theorem cover_prefix (n : ℕ) : prefixLcm Nat.fib n=fibListLcm ((List.range n).map (·+1)) := by
  have append (xs ys : List ℕ) : fibListLcm (xs++ys)=(fibListLcm xs).lcm (fibListLcm ys) := by
    induction xs with
    | nil => simp [fibListLcm]
    | cons m ms ih => simp [fibListLcm,ih,Nat.lcm_assoc]
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixLcm, ih, List.range_succ, append, fibListLcm]

theorem fib_prefix_lcm_strict (n : ℕ) :
    prefixLcm Nat.fib n < prefixLcm Nat.fib (n+1) ↔ 2≤n := by
  have iff : Nat.fib (n+1) ∣ prefixLcm Nat.fib n ↔ n<2 := by
    rw [cover_prefix, fib_dvd_list_lcm]
    constructor
    · rintro (h|h|⟨m,mem,div⟩) <;> try omega
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
      have := List.mem_range.mp hk
      have := Nat.le_of_dvd (by omega : 0<k+1) div
      omega
    · omega
  have pos : 0<prefixLcm Nat.fib (n+1) := by
    clear iff
    induction n with
    | zero => decide
    | succ k ih => exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ih.ne' (Nat.fib_pos.mpr (by omega)).ne')
  have le := Nat.le_of_dvd pos (Nat.dvd_lcm_left (prefixLcm Nat.fib n) (Nat.fib (n+1)))
  change _ ≤ prefixLcm Nat.fib (n+1) at le
  have eq : prefixLcm Nat.fib (n+1)=prefixLcm Nat.fib n ↔ n<2 := by
    rw [← iff]; constructor
    · intro h; exact h ▸ (Nat.dvd_lcm_right (prefixLcm Nat.fib n) (Nat.fib (n+1)))
    · exact Nat.lcm_eq_left
  omega

/-- All represented indices are nonunits and are maximal under divisibility. -/
def ReducedFibIndices (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, x ≠ 1 ∧ x ≠ 2 ∧ ∀ z ∈ xs, x ∣ z → x = z

theorem fib_list_lcm_antichain_unique {xs ys : List ℕ}
    (hx : ReducedFibIndices xs) (hy : ReducedFibIndices ys) :
    fibListLcm xs = fibListLcm ys ↔ ∀ n, n ∈ xs ↔ n ∈ ys := by
  have incl {a b : List ℕ} (ha : ReducedFibIndices a) (hb : ReducedFibIndices b)
      (ab : fibListLcm a ∣ fibListLcm b) (ba : fibListLcm b ∣ fibListLcm a) :
      ∀ x ∈ a, x ∈ b := by
    intro x mem
    obtain ⟨one,two,maximal⟩ := ha x mem
    rcases (fib_list_lcm_dvd_iff a b).mp ab x mem with h|h|⟨y,ym,xy⟩
    · exact (one h).elim
    · exact (two h).elim
    obtain ⟨yone,ytwo,_⟩ := hb y ym
    rcases (fib_list_lcm_dvd_iff b a).mp ba y ym with h|h|⟨z,zm,yz⟩
    · exact (yone h).elim
    · exact (ytwo h).elim
    have xz := maximal z zm (dvd_trans xy yz)
    subst z
    exact (Nat.dvd_antisymm xy yz).symm ▸ ym
  constructor
  · intro eq n
    have ab : fibListLcm xs ∣ fibListLcm ys := eq ▸ dvd_refl _
    have ba : fibListLcm ys ∣ fibListLcm xs := eq ▸ dvd_refl _
    exact ⟨incl hx hy ab ba n, incl hy hx ba ab n⟩
  · intro same
    apply Nat.dvd_antisymm
    · exact (fib_list_lcm_dvd_iff xs ys).2 fun n hn => Or.inr (Or.inr ⟨n,(same n).1 hn,dvd_refl _⟩)
    · exact (fib_list_lcm_dvd_iff ys xs).2 fun n hn => Or.inr (Or.inr ⟨n,(same n).2 hn,dvd_refl _⟩)

/-- First positive position with a divisible term in the sequence k ↦ F_(s*k). -/
def SampledFirst (d s n : ℕ) : Prop :=
  0<n ∧ d ∣ Nat.fib (s*n) ∧ ∀ k, 0<k → d ∣ Nat.fib (s*k) → n≤k

theorem sampled_rank_hits {d r s t : ℕ} (first : FirstZeroIndex d r) (hs : 0<s)
    (eq : s*t = s.lcm r) (k : ℕ) : d ∣ Nat.fib (s*k) ↔ t ∣ k := by
  rw [fib_rank_test first, ← Nat.mul_dvd_mul_iff_left hs (b:=t) (c:=k), eq, Nat.lcm_dvd_iff]
  simp

theorem sampled_rank_lcm {d r s n : ℕ} (first : FirstZeroIndex d r) (hs : 0<s) :
    SampledFirst d s n ↔ s*n=s.lcm r := by
  obtain ⟨t, ht⟩ := Nat.dvd_lcm_left s r
  have pos : 0<t := by
    have nz := Nat.lcm_ne_zero hs.ne' first.1.ne'
    by_contra! z
    simp only [Nat.eq_zero_of_le_zero z, Nat.mul_zero] at ht
    exact nz ht
  have hits := sampled_rank_hits first hs ht.symm
  constructor
  · rintro ⟨hn,hit,minimal⟩
    have a := Nat.le_of_dvd hn ((hits n).mp hit)
    have b := minimal t pos ((hits t).mpr (dvd_refl _))
    simpa [show n=t by omega] using ht.symm
  · intro eq
    have e : n=t := by nlinarith [ht]
    subst n
    exact ⟨pos,(hits t).mpr (dvd_refl _),fun k hk hit => Nat.le_of_dvd hk ((hits k).mp hit)⟩

theorem sampled_primitive_ranks {s n : ℕ} (hs : 0<s) (hn : 0<n) :
    (∃ p : ℕ, p.Prime ∧ SampledFirst p s n) ↔
    ∃ r ∈ Finset.Icc 1 (s*n), r≠1 ∧ r≠2 ∧ r≠6 ∧ r≠12 ∧ s*n=s.lcm r := by
  constructor
  · rintro ⟨p,pp,sp⟩
    have ex : ∃ k, 0<k ∧ p ∣ Nat.fib k := ⟨s*n,Nat.mul_pos hs hn,sp.2.1⟩
    let r := Nat.find ex
    have first : FirstZeroIndex p r := ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,
      fun k hk hit => Nat.find_min' ex ⟨hk,hit⟩⟩
    obtain ⟨h1,h2,h6,h12⟩ := (fibonacci_primitive_iff first.1).mp ⟨p,pp,first⟩
    exact ⟨r,Finset.mem_Icc.mpr ⟨first.1,first.2.2 _ (Nat.mul_pos hs hn) sp.2.1⟩,
      h1,h2,h6,h12,(sampled_rank_lcm first hs).mp sp⟩
  · rintro ⟨r,hr,h1,h2,h6,h12,eq⟩
    obtain ⟨p,pp,first⟩ := (fibonacci_primitive_iff (Finset.mem_Icc.mp hr).1).mpr ⟨h1,h2,h6,h12⟩
    exact ⟨p,pp,(sampled_rank_lcm first hs).mpr eq⟩

theorem sampled_primitive_iff {s n : ℕ} (hs : 0<s) (hn : 0<n) :
    (∃ p : ℕ, p.Prime ∧ SampledFirst p s n) ↔
      (s≠1 ∨ (n≠1 ∧ n≠2 ∧ n≠6 ∧ n≠12)) ∧
      (s≠2 ∨ (n≠1 ∧ n≠6)) ∧ (s≠3 ∨ n≠2) := by
  rw [sampled_primitive_ranks hs hn]
  by_cases small : s*n≤12
  · have bounds := Nat.le_mul_of_pos_right s hn
    have boundn := Nat.le_mul_of_pos_left n hs
    have finite : ∀ a ∈ Finset.Icc 1 12, ∀ b ∈ Finset.Icc 1 12, a*b≤12 →
        ((∃ r ∈ Finset.Icc 1 (a*b), r≠1 ∧ r≠2 ∧ r≠6 ∧ r≠12 ∧ a*b=Nat.lcm a r) ↔
        (a≠1 ∨ (b≠1 ∧ b≠2 ∧ b≠6 ∧ b≠12)) ∧
        (a≠2 ∨ (b≠1 ∧ b≠6)) ∧ (a≠3 ∨ b≠2)) := by decide
    exact finite s (Finset.mem_Icc.mpr ⟨hs,by omega⟩) n (Finset.mem_Icc.mpr ⟨hn,by omega⟩) small
  · have big : 12<s*n := by omega
    have good : (s≠1 ∨ (n≠1 ∧ n≠2 ∧ n≠6 ∧ n≠12)) ∧
        (s≠2 ∨ (n≠1 ∧ n≠6)) ∧ (s≠3 ∨ n≠2) := by
      constructor <;> first | (by_contra! h; obtain ⟨rfl,h⟩ := h; omega) | constructor
      all_goals by_contra! h; obtain ⟨rfl,h⟩ := h; omega
    exact iff_of_true ⟨s*n,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,by omega,by omega,
      by omega,by omega,(Nat.lcm_eq_right (dvd_mul_right s n)).symm⟩ good

/-- Sieve the sampled term at position n using the supplied cofactor positions. -/
def sampledSieve (a n : ℕ) (ks : List ℕ) :=
  fibSieve (ks.map (a * ·)) (Nat.fib (a*n))

theorem sampled_shared_divisor (a m n d : ℕ) :
    d ∣ Nat.fib (a*m.gcd n) ↔ d ∣ Nat.fib (a*m) ∧ d ∣ Nat.fib (a*n) := by
  simpa only [Nat.gcd_mul_left] using fib_shared_divisor (a*m) (a*n) d

theorem sampled_rank_cofactor {a d n : ℕ} (hn : 0<n) :
    SampledFirst d a n ↔ d ∣ Nat.fib (a*n) ∧
      ∀ k q, Nat.Prime q → n=k*q → ¬d ∣ Nat.fib (a*k) := by
  constructor
  · rintro ⟨_,hit,least⟩
    refine ⟨hit,?_⟩
    intro k q pr eq h
    have hk : 0<k := by by_contra! hz; simp_all
    have lt : k<k*q := by simpa using Nat.mul_lt_mul_of_pos_left pr.one_lt hk
    exact lt.not_ge (eq ▸ least k hk h)
  · rintro ⟨hit,miss⟩
    refine ⟨hn,hit,?_⟩
    intro m hm other
    by_contra! early
    let g := n.gcd m
    have small : g<n := lt_of_le_of_lt (Nat.gcd_le_right n hm) early
    obtain ⟨s,eq⟩ := Nat.gcd_dvd_left n m
    change n=g*s at eq
    obtain ⟨q,pr,w,fac⟩ := Nat.exists_prime_and_dvd (show s≠1 by rintro rfl; omega)
    have shared := (sampled_shared_divisor a n m d).2 ⟨hit,other⟩
    exact miss (g*w) q pr (by rw [eq,fac]; ring) (dvd_trans shared (fib_dvd_of_index (a*g) (a*(g*w)) (by simp [← Nat.mul_assoc])))

theorem sampled_sieve_divisors {a n : ℕ} {ks : List ℕ} (ha : 0<a) (hn : 0<n)
    (cuts : PrimeCuts n ks) (d : ℕ) :
    d ∣ sampledSieve a n ks ↔
      d ∣ Nat.fib (a*n) ∧ ∀ j, 0<j → j<n → d.Coprime (Nat.fib (a*j)) := by
  unfold sampledSieve
  rw [fib_sieve_divisors _ _ _ (Nat.fib_pos.mpr (Nat.mul_pos ha hn))]
  simp only [List.forall_mem_map]
  constructor
  · rintro ⟨div,clean⟩
    refine ⟨div,?_⟩
    intro j hj lt
    by_contra bad
    obtain ⟨p,pp,pg⟩ := Nat.exists_prime_and_dvd (show d.gcd (Nat.fib (a*j))≠1 from bad)
    have pd := dvd_trans pg (Nat.gcd_dvd_left ..)
    have pj := dvd_trans pg (Nat.gcd_dvd_right ..)
    have first : SampledFirst p a n := (sampled_rank_cofactor hn).mpr ⟨dvd_trans pd div,by
      intro k q pq eq hit
      have cp := clean k ((cuts k).mpr ⟨q,pq,eq⟩)
      exact pp.not_dvd_one (cp ▸ Nat.dvd_gcd pd hit)⟩
    exact lt.not_ge (first.2.2 _ hj pj)
  · exact fun ⟨h,clean⟩ => ⟨h, fun k mem => clean k (cut_smaller hn cuts mem).1 (cut_smaller hn cuts mem).2⟩

theorem sampled_sieve_prime_powers {a n p : ℕ} {ks : List ℕ} (ha : 0<a) (hn : 0 < n)
    (cuts : PrimeCuts n ks) (pp : p.Prime) (e : ℕ) :
    p^(e+1) ∣ sampledSieve a n ks ↔ p^(e+1) ∣ Nat.fib (a*n) ∧ SampledFirst p a n := by
  rw [sampled_sieve_divisors ha hn cuts]
  have base : p ∣ p^(e+1) := by rw [pow_succ]; exact dvd_mul_left ..
  constructor
  · rintro ⟨full,clean⟩
    refine ⟨full,hn,dvd_trans base full,?_⟩
    intro j hj pj
    by_contra! lt
    have cp := (clean j hj lt).coprime_dvd_left base
    exact (pp.coprime_iff_not_dvd.mp cp) pj
  · rintro ⟨full,first⟩
    exact ⟨full,fun j hj lt => (pp.coprime_iff_not_dvd.mpr (fun pj => lt.not_ge (first.2.2 j hj pj))).pow_left _⟩

private theorem sampled_sieve_unit {a n : ℕ} {ks : List ℕ} (ha : 0<a) (hn : 0 < n) (cuts : PrimeCuts n ks) :
    sampledSieve a n ks=1 ↔ ¬∃ p, p.Prime ∧ SampledFirst p a n := by
  have test (p : ℕ) (pp : p.Prime) : p ∣ sampledSieve a n ks ↔ SampledFirst p a n := by
    simpa [and_iff_right_of_imp (fun (h : SampledFirst p a n) => h.2.1)] using
      sampled_sieve_prime_powers ha hn cuts pp 0
  constructor
  · rintro eq ⟨p,pp,first⟩
    exact pp.not_dvd_one (eq ▸ (test p pp).mpr first)
  · intro no
    by_contra ne
    obtain ⟨p,pp,hit⟩ := Nat.exists_prime_and_dvd ne
    exact no ⟨p,pp,(test p pp).mp hit⟩

theorem sampled_sieve_unit_iff {a n : ℕ} {ks : List ℕ} (ha : 0<a) (hn : 0<n)
    (cuts : PrimeCuts n ks) : sampledSieve a n ks=1 ↔
    (a=1 ∧ (n=1 ∨ n=2 ∨ n=6 ∨ n=12)) ∨ (a=2 ∧ (n=1 ∨ n=6)) ∨ (a=3 ∧ n=2) := by
  rw [sampled_sieve_unit ha hn cuts,sampled_primitive_iff ha hn]
  omega

/-- At the same target term, retaining only every b-th sample can only enlarge the primitive part. -/
theorem sampled_sieve_stride_multiple {a b n : ℕ} {xs ys : List ℕ}
    (ha : 0<a) (hb : 0<b) (hn : 0<n) (fine : PrimeCuts (b*n) xs) (coarse : PrimeCuts n ys) :
    sampledSieve a (b*n) xs ∣ sampledSieve (a*b) n ys := by
  have spec := (sampled_sieve_divisors ha (Nat.mul_pos hb hn) fine _).mp
    (dvd_refl (sampledSieve a (b*n) xs))
  apply (sampled_sieve_divisors (Nat.mul_pos ha hb) hn coarse _).mpr
  refine ⟨by simpa [Nat.mul_assoc] using spec.1,fun j hj hlt => ?_⟩
  simpa [Nat.mul_assoc] using spec.2 (b*j) (Nat.mul_pos hb hj) (Nat.mul_lt_mul_of_pos_left hlt hb)
theorem sampled_sieve_cofactors {a n : ℕ} {ks : List ℕ} (ha : 0<a) (hn : 0<n)
    (cuts : PrimeCuts n ks) (d : ℕ) :
    d ∣ sampledSieve a n ks ↔ d ∣ Nat.fib (a*n) ∧
      ∀ q, q.Prime → q ∣ n → d.Coprime (Nat.fib (a*n/q)) := by
  unfold sampledSieve
  rw [fib_sieve_divisors _ _ _ (Nat.fib_pos.mpr (Nat.mul_pos ha hn))]
  simp only [List.forall_mem_map]
  apply and_congr_right
  intro _
  have index {q k : ℕ} (pr : q.Prime) (eq : n=k*q) : a*n/q=a*k := by
    rw [eq, ← Nat.mul_assoc, Nat.mul_div_cancel _ pr.pos]
  constructor
  · intro clean q pr div
    obtain ⟨k,hk⟩ := div
    have eq : n=k*q := by simpa [Nat.mul_comm] using hk
    rw [index pr eq]
    exact clean k ((cuts k).mpr ⟨q,pr,eq⟩)
  · intro clean k mem
    obtain ⟨q,pr,eq⟩ := (cuts k).mp mem
    rw [← index pr eq]
    exact clean q pr (eq ▸ dvd_mul_left ..)

theorem sampled_sieve_same_support {a b n m : ℕ} {xs ys : List ℕ}
    (ha : 0<a) (hb : 0<b) (hn : 0<n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (target : a*n=b*m)
    (support : ∀ q : ℕ, q.Prime → (q ∣ n ↔ q ∣ m)) :
    sampledSieve a n xs = sampledSieve b m ys := by
  have test (d : ℕ) : d ∣ sampledSieve a n xs ↔ d ∣ sampledSieve b m ys := by
    rw [sampled_sieve_cofactors ha hn cx, sampled_sieve_cofactors hb hm cy, target]
    exact and_congr_right fun _ => ⟨fun h q pr div => h q pr ((support q pr).mpr div),
      fun h q pr div => h q pr ((support q pr).mp div)⟩
  exact Nat.dvd_antisymm ((test _).mp (dvd_refl _)) ((test _).mpr (dvd_refl _))

theorem sampled_sieve_gcd {a b c n m : ℕ} {xs ys zs : List ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hn : 0<n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (cz : PrimeCuts (n.lcm m) zs)
    (same : a*n=b*m) (target : a*n=c*(n.lcm m)) :
    (sampledSieve a n xs).gcd (sampledSieve b m ys) = sampledSieve c (n.lcm m) zs := by
  have pos : 0<n.lcm m := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hn.ne' hm.ne')
  have test (d : ℕ) : d ∣ (sampledSieve a n xs).gcd (sampledSieve b m ys) ↔
      d ∣ sampledSieve c (n.lcm m) zs := by
    rw [Nat.dvd_gcd_iff, sampled_sieve_cofactors ha hn cx, sampled_sieve_cofactors hb hm cy,
      sampled_sieve_cofactors hc pos cz, ← same, ← target]
    constructor
    · rintro ⟨⟨full,left⟩,⟨_,right⟩⟩
      exact ⟨full, fun q pr h => (pr.dvd_lcm.mp h).elim (left q pr) (right q pr)⟩
    · rintro ⟨full,clean⟩
      exact ⟨⟨full,fun q pr h => clean q pr (pr.dvd_lcm.mpr (.inl h))⟩,
        ⟨full,fun q pr h => clean q pr (pr.dvd_lcm.mpr (.inr h))⟩⟩
  exact Nat.dvd_antisymm ((test _).mp (dvd_refl _)) ((test _).mpr (dvd_refl _))

/-- Maximal ordinary first-prime indices among the divisors of h, for h > 0. -/
def fibRankBasis (h : ℕ) : List ℕ :=
  if h=1 ∨ h=2 then [] else if h=6 then [3] else if h=12 then [3,4] else [h]

theorem fib_rank_basis_witnesses {h r : ℕ} (hh : 0<h) (mem : r ∈ fibRankBasis h) :
    r ∣ h ∧ ∃ p : ℕ, p.Prime ∧ FirstZeroIndex p r := by
  have cert (r : ℕ) (hr : 0<r) (ok : r≠1 ∧ r≠2 ∧ r≠6 ∧ r≠12) :=
    (fibonacci_primitive_iff hr).mpr ok
  unfold fibRankBasis at mem
  split at mem
  · simp at mem
  · split at mem
    · simp only [List.mem_singleton] at mem
      subst r; subst h; exact ⟨by decide,cert 3 (by decide) (by decide)⟩
    · split at mem
      · subst h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl
        · exact ⟨by decide,cert 3 (by decide) (by decide)⟩
        · exact ⟨by decide,cert 4 (by decide) (by decide)⟩
      · simp only [List.mem_singleton] at mem
        subst r; exact ⟨dvd_refl _,cert h hh (by omega)⟩

theorem fib_rank_basis_coprime (d h : ℕ) :
    d.Coprime (Nat.fib h) ↔ ∀ r ∈ fibRankBasis h, d.Coprime (Nat.fib r) := by
  by_cases small : h=1 ∨ h=2
  · rcases small with rfl|rfl <;> simp [fibRankBasis]
  by_cases six : h=6
  · subst h
    rw [show Nat.fib 6=Nat.fib 3^3 by decide]
    simp [fibRankBasis]
  by_cases twelve : h=12
  · subst h
    rw [show Nat.fib 12=Nat.fib 3^4*Nat.fib 4^2 by decide]
    simp [fibRankBasis,Nat.coprime_mul_iff_right]
  simp [fibRankBasis,small,six,twelve]

theorem sampled_sieve_rank_cut {a n h : ℕ} {xs : List ℕ} (ha : 0<a) (hn : 0<n)
    (cx : PrimeCuts n xs) (div : h ∣ a*n) (witness : ∃ p : ℕ, p.Prime ∧ FirstZeroIndex p h) :
    (sampledSieve a n xs).Coprime (Nat.fib h) ↔ a.lcm h ≠ a*n := by
  obtain ⟨p,pp,first⟩ := witness
  constructor
  · intro clean eq
    have sample := (sampled_rank_lcm first ha).mpr eq.symm
    have pd : p ∣ sampledSieve a n xs := by
      simpa using (sampled_sieve_prime_powers ha hn cx pp 0).mpr ⟨by simpa using sample.2.1,sample⟩
    exact pp.not_dvd_one (clean ▸ Nat.dvd_gcd pd first.2.1)
  · intro ne
    obtain ⟨k,hk⟩ := Nat.dvd_lcm_left a h
    have ldiv : a.lcm h ∣ a*n := Nat.lcm_dvd (dvd_mul_right ..) div
    have kn : k ∣ n := (Nat.mul_dvd_mul_iff_left ha).mp (hk ▸ ldiv)
    have kp : 0<k := by
      by_contra! z
      have nz := Nat.lcm_ne_zero ha.ne' first.1.ne'
      simp only [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at hk
      exact nz hk
    have lt : k<n := lt_of_le_of_ne (Nat.le_of_dvd hn kn) (fun e => ne (hk.trans (congrArg (a*·) e)))
    have clean := ((sampled_sieve_divisors ha hn cx _).mp (dvd_refl _)).2 k kp lt
    exact clean.coprime_dvd_right (fib_dvd_of_index _ _ (hk ▸ Nat.dvd_lcm_right a h))

theorem sampled_sieve_coprime_test {a n h : ℕ} {xs : List ℕ} (ha : 0<a) (hn : 0<n)
    (cx : PrimeCuts n xs) (hh : 0<h) (div : h ∣ a*n) :
    (sampledSieve a n xs).Coprime (Nat.fib h) ↔ ∀ r ∈ fibRankBasis h, a.lcm r ≠ a*n := by
  rw [fib_rank_basis_coprime]
  apply forall_congr'; intro r
  apply forall_congr'; intro mem
  obtain ⟨rh,w⟩ := fib_rank_basis_witnesses hh mem
  exact sampled_sieve_rank_cut ha hn cx (dvd_trans rh div) w

/-- Arithmetic comparison of primitive parts at one fixed Fibonacci term. -/
def SampledInclusion (a n m : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → ∀ r ∈ fibRankBasis (a*n/q), a.lcm r ≠ a*n

theorem sampled_sieve_dvd_test {a b n m : ℕ} {xs ys : List ℕ}
    (ha : 0<a) (hb : 0<b) (hn : 0<n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (target : a*n=b*m) :
    sampledSieve a n xs ∣ sampledSieve b m ys ↔ SampledInclusion a n m := by
  have full := ((sampled_sieve_divisors ha hn cx _).mp (dvd_refl _)).1
  rw [sampled_sieve_cofactors hb hm cy,←target, and_iff_right full]
  unfold SampledInclusion
  apply forall_congr'; intro q
  apply forall_congr'; intro pp
  apply forall_congr'; intro qm
  have qN : q ∣ a*n := target ▸ dvd_trans qm (dvd_mul_left ..)
  have pos := Nat.mul_pos ha hn
  exact sampled_sieve_coprime_test ha hn cx
    (Nat.div_pos (Nat.le_of_dvd pos qN) pp.pos) (Nat.div_dvd_of_dvd qN)

theorem sampled_sieve_eq_test {a b n m : ℕ} {xs ys : List ℕ}
    (ha : 0<a) (hb : 0<b) (hn : 0<n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (target : a*n=b*m) :
    sampledSieve a n xs=sampledSieve b m ys ↔ SampledInclusion a n m ∧ SampledInclusion b m n := by
  rw [←sampled_sieve_dvd_test ha hb hn hm cx cy target,←sampled_sieve_dvd_test hb ha hm hn cy cx target.symm]
  exact ⟨fun h => ⟨h ▸ dvd_refl _,h ▸ dvd_refl _⟩,fun ⟨h,k⟩ => Nat.dvd_antisymm h k⟩

theorem lcm_prime_cofactor_eq {a n q : ℕ} (ha : 0<a) (hn : 0<n) (pq : q.Prime)
    (qd : q ∣ a*n) : a.lcm (a*n/q) = a*n ↔ ¬q ∣ n := by
  obtain ⟨c, hc⟩ := qd
  have cp : 0<c := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at hc
    omega
  have factor : a*n/q = c := by simp [hc, pq.ne_zero]
  rw [factor]
  have ac : a ∣ c ↔ q ∣ n := by
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,Nat.eq_of_mul_eq_mul_left ha (by rw [hc,hk]; ac_rfl)⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,Nat.eq_of_mul_eq_mul_left pq.pos (by rw [←hc,hk]; ac_rfl)⟩
  have cd : c ∣ a.lcm c := Nat.dvd_lcm_right a c
  obtain ⟨t, ht⟩ := cd
  have ld : a.lcm c ∣ a*n := Nat.lcm_dvd (dvd_mul_right ..) (hc ▸ dvd_mul_left ..)
  have td : t ∣ q := by
    apply (Nat.mul_dvd_mul_iff_left cp).mp
    simpa [← ht, Nat.mul_comm c q, ←hc] using ld
  constructor
  · intro eq h
    have small := Nat.lcm_eq_right ((ac).mpr h)
    have : c < q*c := by nlinarith [pq.one_lt]
    omega
  · intro h
    rcases (Nat.dvd_prime pq).mp td with e|e
    · exfalso
      apply h
      apply ac.mp
      simpa [ht,e] using (Nat.dvd_lcm_left a c)
    · rw [ht,e,hc,Nat.mul_comm]

/-- At a target whose maximal proper divisors all carry primitive primes, divisibility
    of primitive parts is exactly reverse containment of the position prime factors. -/
theorem sampled_sieve_regular_dvd {a b n m : ℕ} {xs ys : List ℕ}
    (ha : 0<a) (hb : 0<b) (hn : 0<n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (target : a*n=b*m)
    (regular : ∀ q : ℕ, q.Prime → q ∣ m →
      a*n/q ≠ 1 ∧ a*n/q ≠ 2 ∧ a*n/q ≠ 6 ∧ a*n/q ≠ 12) :
    sampledSieve a n xs ∣ sampledSieve b m ys ↔
      ∀ q : ℕ, q.Prime → q ∣ m → q ∣ n := by
  rw [sampled_sieve_dvd_test ha hb hn hm cx cy target]
  unfold SampledInclusion
  apply forall_congr'; intro q
  apply forall_congr'; intro pq
  apply forall_congr'; intro qm
  have qt : q ∣ a*n := target ▸ dvd_trans qm (dvd_mul_left ..)
  obtain ⟨h1,h2,h6,h12⟩ := regular q pq qm
  simp [fibRankBasis, h1, h2, h6, h12, lcm_prime_cofactor_eq ha hn pq qt]


theorem sampled_sieve_regular_eq {a b n m : ℕ} {xs ys : List ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (target : a*n=b*m)
    (regular : ∀ q : ℕ, q.Prime → q ∣ a*n →
      a*n/q ≠ 1 ∧ a*n/q ≠ 2 ∧ a*n/q ≠ 6 ∧ a*n/q ≠ 12) :
    sampledSieve a n xs = sampledSieve b m ys ↔
      ∀ q : ℕ, q.Prime → (q ∣ n ↔ q ∣ m) := by
  have left := sampled_sieve_regular_dvd ha hb hn hm cx cy target (fun q pq qm =>
    regular q pq (target ▸ dvd_trans qm (dvd_mul_left ..)))
  have right := sampled_sieve_regular_dvd hb ha hm hn cy cx target.symm (fun q pq qn => by
    rw [←target]; exact regular q pq (dvd_trans qn (dvd_mul_left ..)))
  constructor
  · intro eq q pq
    exact ⟨right.mp (eq ▸ dvd_refl _) q pq, left.mp (eq ▸ dvd_refl _) q pq⟩
  · exact sampled_sieve_same_support ha hb hn hm cx cy target

/-- Complementary divisor pairs exchange lcm and gcd at a fixed target. -/
theorem lcm_complement_product {a n r t : ℕ} (hn : 0 < n) (ht : 0 < t) (same : a*n = r*t) :
    a.lcm r * t.gcd n = a*n := by
  have scaled : (n*t) * a.lcm r = (a*n) * t.lcm n := by
    rw [← Nat.lcm_mul_left, ← Nat.lcm_mul_left]
    congr 1
    · ac_rfl
    · calc (n*t)*r = (r*t)*n := by ac_rfl
           _ = _ := by rw [←same]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn ht)
  calc
    (n*t)*(a.lcm r*t.gcd n) = ((n*t)*a.lcm r)*t.gcd n := by ac_rfl
    _ = (a*n)*(t.gcd n*t.lcm n) := by rw [scaled]; ac_rfl
    _ = _ := by rw [Nat.gcd_mul_lcm]; ac_rfl

theorem lcm_complement_full {a n r t : ℕ} (ha : 0 < a) (hn : 0 < n) (ht : 0 < t)
    (same : a*n = r*t) : a.lcm r = a*n ↔ t.Coprime n := by
  have prod := lcm_complement_product hn ht same
  change _ ↔ t.gcd n = 1
  constructor
  · intro eq
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hn)
    simpa [eq] using prod
  · intro unit
    simpa [unit] using prod

def CutCovered (n q h : ℕ) : Prop :=
  q ∣ n ∨ h=1 ∨ h=2 ∨ (h=6 ∧ 2 ∣ n) ∨ (h=12 ∧ 2 ∣ n ∧ 3 ∣ n)

theorem sampled_cut_covered_iff {a n h q : ℕ} (ha : 0 < a) (hn : 0 < n)
    (pq : q.Prime) (same : a*n=h*q) :
    (∀ r ∈ fibRankBasis h, a.lcm r ≠ a*n) ↔ CutCovered n q h := by
  have two := Nat.prime_two.coprime_iff_not_dvd (n := n)
  have three := Nat.prime_three.coprime_iff_not_dvd (n := n)
  have qp := pq.pos
  have prime := pq.coprime_iff_not_dvd (n := n)
  by_cases h1 : h=1
  · simp [fibRankBasis, CutCovered, h1]
  by_cases h2 : h=2
  · simp [fibRankBasis, CutCovered, h2]
  by_cases h6 : h=6
  · have eq : a*n = 3*(2*q) := by rw [same,h6]; ring
    simp [fibRankBasis, CutCovered, h6, lcm_complement_full ha hn (Nat.mul_pos (by decide) pq.pos) eq,
      Nat.coprime_mul_iff_left, two, prime, or_comm] <;> omega
  by_cases h12 : h=12
  · have eq3 : a*n = 3*(2*(2*q)) := by rw [same,h12]; ring
    have eq4 : a*n = 4*(3*q) := by rw [same,h12]; ring
    have t3 := lcm_complement_full ha hn (by positivity) eq3
    have t4 := lcm_complement_full ha hn (by positivity) eq4
    norm_num [h12, fibRankBasis, CutCovered]
    rw [t3,t4]
    simp only [Nat.coprime_mul_iff_left, two, three, prime]
    tauto
  simp [fibRankBasis, CutCovered, h1, h2, h6, h12, lcm_complement_full ha hn pq.pos same, prime]

theorem sampled_sieve_complete_dvd {a b n m : ℕ} {xs ys : List ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (target : a*n=b*m) :
    sampledSieve a n xs ∣ sampledSieve b m ys ↔
      ∀ q : ℕ, q.Prime → q ∣ m → CutCovered n q (a*n/q) := by
  rw [sampled_sieve_dvd_test ha hb hn hm cx cy target]
  unfold SampledInclusion
  apply forall_congr'; intro q
  apply forall_congr'; intro pq
  apply forall_congr'; intro qm
  have qt : q ∣ a*n := target ▸ dvd_trans qm (dvd_mul_left ..)
  exact sampled_cut_covered_iff ha hn pq (Nat.div_mul_cancel qt).symm

theorem sampled_sieve_complete_eq {a b n m : ℕ} {xs ys : List ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (target : a*n=b*m) :
    sampledSieve a n xs = sampledSieve b m ys ↔
      (∀ q : ℕ, q.Prime → q ∣ m → CutCovered n q (a*n/q)) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → CutCovered m q (b*m/q)) := by
  rw [←sampled_sieve_complete_dvd ha hb hn hm cx cy target,
      ←sampled_sieve_complete_dvd hb ha hm hn cy cx target.symm]
  exact ⟨fun eq => ⟨eq ▸ dvd_refl _,eq ▸ dvd_refl _⟩,fun ⟨h,k⟩ => Nat.dvd_antisymm h k⟩

/-- A target admits at most one prime with cofactor 1, 2, 6 or 12. -/
theorem exceptional_cut_unique {p q N : ℕ} (pp : p.Prime) (pq : q.Prime)
    (left : N=p ∨ N=2*p ∨ N=6*p ∨ N=12*p)
    (right : N=q ∨ N=2*q ∨ N=6*q ∨ N=12*q) : p=q := by
  have chain : p ∣ q ∨ q ∣ p := by
    rcases left with h|h|h|h <;> rcases right with k|k|k|k <;>
      first | (left; first | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩ | exact ⟨3, by omega⟩ | exact ⟨6, by omega⟩ | exact ⟨12, by omega⟩)
            | (right; first | exact ⟨2, by omega⟩ | exact ⟨3, by omega⟩ | exact ⟨6, by omega⟩ | exact ⟨12, by omega⟩)
  exact chain.elim ((Nat.prime_dvd_prime_iff_eq pp pq).mp) (fun d => ((Nat.prime_dvd_prime_iff_eq pq pp).mp d).symm)

theorem sampled_cut_coprime {a n h q : ℕ} {xs : List ℕ} (ha : 0 < a) (hn : 0 < n)
    (cx : PrimeCuts n xs) (pq : q.Prime) (same : a*n=h*q) :
    CutCovered n q h ↔ (sampledSieve a n xs).Coprime (Nat.fib h) := by
  have hh : 0 < h := by by_contra! z; simp only [Nat.eq_zero_of_le_zero z, Nat.zero_mul] at same; exact (Nat.mul_pos ha hn).ne' same
  rw [←sampled_cut_covered_iff ha hn pq same, sampled_sieve_coprime_test ha hn cx hh (same ▸ dvd_mul_right ..)]

/-- The covered prime divisors of the target uniquely identify the sampled part. -/
theorem sampled_sieve_signature_eq {a b n m : ℕ} {xs ys : List ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hm : 0 < m) (cx : PrimeCuts n xs) (cy : PrimeCuts m ys)
    (target : a*n=b*m) : sampledSieve a n xs = sampledSieve b m ys ↔
    ∀ q : ℕ, q.Prime → q ∣ a*n → (CutCovered n q (a*n/q) ↔ CutCovered m q (a*n/q)) := by
  constructor
  · intro eq q pq d
    have fact := (Nat.div_mul_cancel d).symm
    rw [sampled_cut_coprime ha hn cx pq fact, sampled_cut_coprime hb hm cy pq (target.symm.trans fact), eq]
  · intro sig
    apply (sampled_sieve_complete_eq ha hb hn hm cx cy target).mpr
    constructor
    · intro q pq d
      exact (sig q pq (target ▸ dvd_trans d (dvd_mul_left ..))).mpr (Or.inl d)
    · intro q pq d
      rw [←target]
      exact (sig q pq (dvd_trans d (dvd_mul_left ..))).mp (Or.inl d)

/-- Enumerate the supported bit patterns when one distinguished prime is forced
    by the presence of every required prime. A true flag marks a requirement. -/
def sampledSignatures : List Bool → Bool → List (List Bool)
  | [], missed => if missed then [[false], [true]] else [[true]]
  | flag :: flags, missed =>
    ((sampledSignatures flags (missed || flag)).map (false :: ·)) ++
    ((sampledSignatures flags missed).map (true :: ·))

theorem sampled_signature_count (flags : List Bool) :
    (sampledSignatures flags true).length = 2 * 2^flags.length ∧
    (sampledSignatures flags false).length + 2^(flags.count false) = 2 * 2^flags.length := by
  induction flags with
  | nil => decide
  | cons flag flags ih =>
    cases flag <;> simp [sampledSignatures, pow_succ] at * <;> omega

/-- At an exceptional target, every other prime records ordinary support. -/
theorem sampled_sieve_one_cut_eq {a b n m q : ℕ} {xs ys : List ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (cx : PrimeCuts n xs) (cy : PrimeCuts m ys) (target : a*n=b*m) (pq : q.Prime)
    (exc : a*n=q ∨ a*n=2*q ∨ a*n=6*q ∨ a*n=12*q) :
    sampledSieve a n xs = sampledSieve b m ys ↔
    (CutCovered n q (a*n/q) ↔ CutCovered m q (a*n/q)) ∧
    ∀ p : ℕ, p.Prime → p ∣ a*n → p ≠ q → (p ∣ n ↔ p ∣ m) := by
  have dq : q ∣ a*n := by rcases exc with h|h|h|h <;> simp [h]
  have ordinary (p : ℕ) (pp : p.Prime) (d : p ∣ a*n) (ne : p ≠ q) (u : ℕ) :
      CutCovered u p (a*n/p) ↔ p ∣ u := by
    have fact := (Nat.div_mul_cancel d).symm
    have reg : ¬(a*n/p=1 ∨ a*n/p=2 ∨ a*n/p=6 ∨ a*n/p=12) := by
      intro bad
      apply ne
      apply exceptional_cut_unique pp pq _ exc
      rcases bad with h|h|h|h <;> rw [h] at fact <;> simp_all
    unfold CutCovered
    tauto
  rw [sampled_sieve_signature_eq ha hb hn hm cx cy target]
  constructor
  · intro h
    exact ⟨h q pq dq, fun p pp d ne => (ordinary p pp d ne n).symm.trans ((h p pp d).trans (ordinary p pp d ne m))⟩
  · rintro ⟨special,rest⟩ p pp d
    by_cases eq : p=q
    · exact eq ▸ special
    · rw [ordinary p pp d eq n, ordinary p pp d eq m]
      exact rest p pp d eq

def strideUnrank : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, i => i%r :: strideUnrank rs (i/r)

def strideRank : List ℕ → List ℕ → ℕ
  | r :: rs, d :: ds => d + r * strideRank rs ds
  | _, _ => 0

def strideDigits : List ℕ → List ℕ → Prop
  | [], [] => True
  | r :: rs, d :: ds => d < r ∧ strideDigits rs ds
  | _, _ => False

theorem stride_rank_unrank (rs : List ℕ) (i : ℕ) (bound : i < rs.prod) :
    strideDigits rs (strideUnrank rs i) ∧ strideRank rs (strideUnrank rs i) = i := by
  induction rs generalizing i with
  | nil => simp_all [strideUnrank, strideRank, strideDigits]
  | cons r rs ih =>
    simp only [List.prod_cons] at bound
    have hr : 0 < r := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at bound
    obtain ⟨valid,inv⟩ := ih (i/r) ((Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm] using bound))
    exact ⟨⟨Nat.mod_lt _ hr, valid⟩, by simpa [strideUnrank, strideRank, inv] using Nat.mod_add_div i r⟩

theorem stride_unrank_rank (rs ds : List ℕ) (valid : strideDigits rs ds) :
    strideRank rs ds < rs.prod ∧ strideUnrank rs (strideRank rs ds) = ds := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [strideDigits, strideRank, strideUnrank]
  | cons r rs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨small,tail⟩ := valid
      have hr : 0 < r := Nat.zero_lt_of_lt small
      obtain ⟨bound,inv⟩ := ih ds tail
      have rem : (d+r*strideRank rs ds)%r = d := by simp [Nat.mod_eq_of_lt small]
      have quot : (d+r*strideRank rs ds)/r = strideRank rs ds := by simp [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt small]
      constructor
      · change d+r*strideRank rs ds < r*rs.prod
        calc d+r*strideRank rs ds < r*(strideRank rs ds+1) := by nlinarith
             _ ≤ _ := Nat.mul_le_mul_left _ bound
      · simp [strideRank,strideUnrank,rem,quot,inv]

/-- With all other support fixed, an exceptional prime is free precisely when
    its requirements have already been met independently of that prime. -/
theorem cut_class_flexible {n m q h : ℕ}
    (two : q ≠ 2 → (2 ∣ n ↔ 2 ∣ m)) (three : q ≠ 3 → (3 ∣ n ↔ 3 ∣ m)) :
    (CutCovered n q h ↔ CutCovered m q h) ↔
      ((q ∣ n ↔ q ∣ m) ∨ h=1 ∨ h=2 ∨ (h=6 ∧ q≠2 ∧ 2 ∣ n) ∨
        (h=12 ∧ q≠2 ∧ q≠3 ∧ 2 ∣ n ∧ 3 ∣ n)) := by
  unfold CutCovered
  by_cases h2 : q=2 <;> by_cases h3 : q=3 <;> simp_all <;> tauto

/-- Enumerate all valuation vectors in intervals of given lower endpoints and widths. -/
def strideBox : List (ℕ × ℕ) → List (List ℕ)
  | [] => [[]]
  | (lo, width) :: axes => (List.range width).flatMap fun d =>
    (strideBox axes).map ((lo + d) :: ·)

theorem stride_box_count (axes : List (ℕ × ℕ)) :
    (strideBox axes).length = (axes.map Prod.snd).prod := by
  induction axes with
  | nil => rfl
  | cons axis axes ih =>
    obtain ⟨lo,w⟩ := axis
    simp [strideBox, List.length_flatMap, ih]

/-- Sizes of the stride classes. Each axis records whether a prime is required
    and how many positive exponents it can have in a sample position. -/
def strideWeights : List (Bool × ℕ) → ℕ → Bool → List ℕ
  | [], e, missed => if missed then [1, e] else [1+e]
  | (required, c) :: axes, e, missed =>
    strideWeights axes e (missed || required) ++ (strideWeights axes e missed).map (c * ·)

def strideMoment (k : ℕ) (ws : List ℕ) := (ws.map (· ^ k)).sum

def strideOrdinaryMass (k : ℕ) (axes : List (Bool × ℕ)) :=
  (axes.map fun axis => 1 + axis.2 ^ k).prod

def strideRequiredMass (k : ℕ) (axes : List (Bool × ℕ)) :=
  (axes.map fun axis => if axis.1 then axis.2 ^ k else 1 + axis.2 ^ k).prod

theorem stride_moment_join (k c : ℕ) (xs ys : List ℕ) :
    strideMoment k (xs ++ ys.map (c * ·)) = strideMoment k xs + c^k * strideMoment k ys := by
  have scaled : strideMoment k (ys.map (c * ·)) = c^k * strideMoment k ys := by
    induction ys with
    | nil => simp [strideMoment]
    | cons y ys ih => simpa [strideMoment, mul_pow, Nat.mul_add] using congrArg (c^k*y^k + ·) ih
  simpa [strideMoment] using congrArg (strideMoment k xs + ·) scaled

/-- The balance form also covers order zero, where merging two classes loses one. -/
theorem stride_class_moments (axes : List (Bool × ℕ)) (e k : ℕ) :
    strideMoment k (strideWeights axes e true) = (1+e^k)*strideOrdinaryMass k axes ∧
    strideMoment k (strideWeights axes e false) + (1+e^k)*strideRequiredMass k axes =
      (1+e^k)*strideOrdinaryMass k axes + (1+e)^k*strideRequiredMass k axes := by
  induction axes with
  | nil => simp [strideWeights, strideMoment, strideOrdinaryMass, strideRequiredMass, Nat.add_comm]
  | cons axis axes ih =>
    obtain ⟨flag,c⟩ := axis
    rcases ih with ⟨full,forced⟩
    have merge {U A R M B : ℕ} (H : U+A*R=A*M+B*R) (x : ℕ) :
        (U+x*U + A*((1+x)*R) = A*((1+x)*M)+B*((1+x)*R)) ∧
        (A*M+x*U + A*(x*R) = A*((1+x)*M)+B*(x*R)) := by
      constructor
      · calc _ = (1+x)*(U+A*R) := by ring
             _ = _ := by rw [H]; ring
      · calc _ = A*M+x*(U+A*R) := by ring
             _ = _ := by rw [H]; ring
    have mass := merge forced (c^k)
    cases flag <;> constructor
    · simp [strideWeights, stride_moment_join, full, strideOrdinaryMass]; ring
    · simpa [strideWeights, stride_moment_join, strideOrdinaryMass, strideRequiredMass] using mass.1
    · simp [strideWeights, stride_moment_join, full, strideOrdinaryMass]; ring
    · simpa [strideWeights, stride_moment_join, full, strideOrdinaryMass, strideRequiredMass] using mass.2

theorem stride_pair_collisions (axes : List (Bool × ℕ)) (e : ℕ) :
    strideMoment 2 (strideWeights axes e false) = (1+e^2)*strideOrdinaryMass 2 axes + 2*e*strideRequiredMass 2 axes := by
  have h := (stride_class_moments axes e 2).2
  nlinarith only [h, show (1+e)^2*strideRequiredMass 2 axes = (1+e^2)*strideRequiredMass 2 axes + 2*e*strideRequiredMass 2 axes by ring]

/-- Interval descriptions of every stride class, in the order used by `strideWeights`. -/
def strideLayouts : List (Bool × ℕ) → ℕ → Bool → List (List (ℕ × ℕ))
  | [], e, missed => if missed then [[(0,1)], [(1,e)]] else [[(0,1+e)]]
  | (req,c) :: axes, e, missed =>
    ((strideLayouts axes e (missed || req)).map ((0,1) :: ·)) ++
    ((strideLayouts axes e missed).map ((1,c) :: ·))

theorem stride_weights_box_sizes (axes : List (Bool × ℕ)) (e : ℕ) (missed : Bool) :
    ((strideLayouts axes e missed).map fun box => (strideBox box).length) = strideWeights axes e missed := by
  simp only [stride_box_count]
  induction axes generalizing missed with
  | nil => cases missed <;> simp [strideLayouts, strideWeights]
  | cons axis axes ih =>
    obtain ⟨req,c⟩ := axis
    simp [strideLayouts, strideWeights, List.map_map, Function.comp_def, ←ih]

theorem stride_distinct_pairs (ws : List ℕ) :
    (ws.map fun w => w*(w-1)).sum + strideMoment 1 ws = strideMoment 2 ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have localCount : w*(w-1)+w=w^2 := by cases w <;> simp [pow_two, Nat.add_mul, Nat.mul_add]
    simp only [strideMoment, List.map_cons, List.sum_cons, pow_one] at *
    omega

/-- Product of target primes whose earlier cofactor term meets the proposed divisor. -/
def inverseMarker (N d : ℕ) : List ℕ → ℕ
  | [] => 1
  | p::ps => if d.Coprime (Nat.fib (N/p)) then inverseMarker N d ps else p*inverseMarker N d ps

def inversePosition (N d : ℕ) (ps : List ℕ) := stripCommon N N (inverseMarker N d ps)
def inverseStride (N d : ℕ) (ps : List ℕ) := N / inversePosition N d ps

theorem inverse_marker_prime {N d q : ℕ} {ps : List ℕ} (pq : q.Prime) (primes : ∀ p ∈ ps, Nat.Prime p) :
    q ∣ inverseMarker N d ps ↔ q ∈ ps ∧ ¬d.Coprime (Nat.fib (N/q)) := by
  induction ps with
  | nil => simp [inverseMarker, pq.not_dvd_one]
  | cons p ps ih =>
    have pp := primes p (by simp)
    have tail := ih (fun r h => primes r (by simp [h]))
    rw [inverseMarker]
    split <;> rename_i good
    · rw [tail, List.mem_cons]
      by_cases eq : q=p
      · subst p; tauto
      · tauto
    · rw [pq.dvd_mul, Nat.prime_dvd_prime_iff_eq pq pp, tail, List.mem_cons]
      by_cases eq : q=p
      · subst p; tauto
      · tauto

theorem sampled_sieve_inverse_position {a n d : ℕ} {xs ps : List ℕ} (ha : 0 < a) (hn : 0 < n)
    (cx : PrimeCuts n xs) (catalog : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q ∣ a*n) :
    d ∣ sampledSieve a n xs ↔ d ∣ Nat.fib (a*n) ∧ n ∣ inversePosition (a*n) d ps := by
  rw [sampled_sieve_cofactors ha hn cx, inversePosition, strip_common_spec _ _ _ _ (Nat.mul_pos ha hn) le_rfl,
    and_iff_right (dvd_mul_left n a)]
  apply and_congr_right; intro _
  have marker (q : ℕ) (pq : q.Prime) (div : q ∣ n) :
      q ∣ inverseMarker (a*n) d ps ↔ ¬d.Coprime (Nat.fib (a*n/q)) := by
    rw [inverse_marker_prime pq (fun p hp => ((catalog p).mp hp).1),
      and_iff_right ((catalog q).mpr ⟨pq, dvd_trans div (dvd_mul_left ..)⟩)]
  constructor
  · intro clean
    by_contra bad
    obtain ⟨q,pq,h⟩ := Nat.exists_prime_and_dvd (show n.gcd (inverseMarker (a*n) d ps) ≠ 1 from bad)
    have qn := dvd_trans h (Nat.gcd_dvd_left ..)
    exact ((marker q pq qn).mp (dvd_trans h (Nat.gcd_dvd_right ..))) (clean q pq qn)
  · intro unit q pq qn
    by_contra bad
    have h := Nat.dvd_gcd qn ((marker q pq qn).mpr bad)
    exact pq.not_dvd_one (unit ▸ h)

theorem inverse_stride_factorization {N d : ℕ} (ps : List ℕ) (pos : 0 < N) :
    0 < inversePosition N d ps ∧ 0 < inverseStride N d ps ∧ inverseStride N d ps * inversePosition N d ps = N := by
  have spec := (strip_common_spec N N (inverseMarker N d ps) (inversePosition N d ps) pos le_rfl).mp (dvd_refl _)
  have fac := Nat.div_mul_cancel spec.1
  have hm := Nat.pos_of_dvd_of_pos spec.1 pos
  exact ⟨hm, Nat.div_pos (Nat.le_of_dvd pos spec.1) hm, fac⟩

theorem complementary_stride_dvd {a n b m : ℕ} (hb : 0 < b) (hn : 0 < n) (same : a*n=b*m) :
    n ∣ m ↔ b ∣ a := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,Nat.eq_of_mul_eq_mul_right hn (by rw [same]; ring)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,Nat.eq_of_mul_eq_mul_left hb (by rw [←same]; ring)⟩

theorem sampled_sieve_inverse_stride {a n d : ℕ} {xs ps : List ℕ} (ha : 0 < a) (hn : 0 < n)
    (cx : PrimeCuts n xs) (catalog : ∀ q : ℕ, q ∈ ps ↔ Nat.Prime q ∧ q ∣ a*n) :
    d ∣ sampledSieve a n xs ↔ d ∣ Nat.fib (a*n) ∧ inverseStride (a*n) d ps ∣ a := by
  obtain ⟨_,hb,fac⟩ := inverse_stride_factorization (d:=d) ps (Nat.mul_pos ha hn)
  rw [sampled_sieve_inverse_position ha hn cx catalog, complementary_stride_dvd hb hn fac.symm]

theorem sampled_sieve_stride_monotone {a n b m : ℕ} {xs ys : List ℕ}
    (ha : 0 < a) (hn : 0 < n) (hb : 0 < b) (hm : 0 < m) (cx : PrimeCuts n xs) (cy : PrimeCuts m ys)
    (same : a*n=b*m) (div : b ∣ a) : sampledSieve b m ys ∣ sampledSieve a n xs := by
  have nm := (complementary_stride_dvd hb hn same).mpr div
  obtain ⟨full,clean⟩ := (sampled_sieve_cofactors hb hm cy _).mp (dvd_refl _)
  apply (sampled_sieve_cofactors ha hn cx _).mpr
  rw [same]
  exact ⟨full,fun q pq qn => clean q pq (dvd_trans qn nm)⟩

theorem sampled_sieve_inverse_image {N d : ℕ} {ps ys : List ℕ} (pos : 0 < N)
    (catalog : ∀ q : ℕ, q ∈ ps ↔ Nat.Prime q ∧ q ∣ N) (cy : PrimeCuts (inversePosition N d ps) ys) :
    (∃ a n xs, 0 < a ∧ 0 < n ∧ a*n=N ∧ PrimeCuts n xs ∧ sampledSieve a n xs=d) ↔
    sampledSieve (inverseStride N d ps) (inversePosition N d ps) ys=d := by
  obtain ⟨hm,hb,fac⟩ := inverse_stride_factorization (d:=d) ps pos
  constructor
  · rintro ⟨a,n,xs,ha,hn,same,cx,hit⟩
    have query := sampled_sieve_inverse_stride (d:=d) ha hn cx (same ▸ catalog)
    rw [same] at query
    obtain ⟨full,need⟩ := query.mp (hit ▸ dvd_refl _)
    apply Nat.dvd_antisymm
    · exact dvd_trans (sampled_sieve_stride_monotone ha hn hb hm cx cy (same.trans fac.symm) need) (dvd_of_eq hit)
    · have atBase := sampled_sieve_inverse_stride (d:=d) hb hm cy (fac ▸ catalog)
      rw [fac] at atBase
      exact atBase.mpr ⟨full,dvd_refl _⟩
  · intro hit
    exact ⟨_,_,_,hb,hm,fac,cy,hit⟩

/-- Least common multiple of the individual stride requirements. -/
def inverseBatch (N : ℕ) (ps : List ℕ) : List ℕ → ℕ
  | [] => 1
  | d::ds => Nat.lcm (inverseStride N d ps) (inverseBatch N ps ds)

def mixedStrideTest (N : ℕ) (ps required forbidden : List ℕ) (s : ℕ) : Prop :=
  (∀ d ∈ required, d ∣ Nat.fib N) ∧ inverseBatch N ps required ∣ s ∧
  ∀ d ∈ forbidden, d ∣ Nat.fib N → ¬inverseStride N d ps ∣ s

theorem inverse_batch_dvd (N s : ℕ) (ps ds : List ℕ) :
    inverseBatch N ps ds ∣ s ↔ ∀ d ∈ ds, inverseStride N d ps ∣ s := by
  induction ds with
  | nil => simp [inverseBatch]
  | cons d ds ih => simp [inverseBatch, Nat.lcm_dvd_iff, ih]

theorem inverse_batch_target {N : ℕ} (pos : 0<N) (ps ds : List ℕ) :
    inverseBatch N ps ds ∣ N := by
  apply (inverse_batch_dvd ..).mpr
  intro d _
  exact ⟨_, (inverse_stride_factorization (d:=d) ps pos).2.2.symm⟩

theorem sampled_sieve_mixed_test {a n : ℕ} {xs ps : List ℕ} (ha : 0<a) (hn : 0<n)
    (cx : PrimeCuts n xs) (catalog : ∀ q : ℕ, q ∈ ps ↔ Nat.Prime q ∧ q ∣ a*n)
    (required forbidden : List ℕ) :
    ((∀ d ∈ required, d ∣ sampledSieve a n xs) ∧ (∀ d ∈ forbidden, ¬d ∣ sampledSieve a n xs)) ↔
    mixedStrideTest (a*n) ps required forbidden a := by
  simp only [mixedStrideTest, inverse_batch_dvd, sampled_sieve_inverse_stride ha hn cx catalog]
  grind

theorem inverse_batch_feasible {N : ℕ} (pos : 0<N) (ps required forbidden : List ℕ) :
    (∃ s : ℕ, 0<s ∧ s ∣ N ∧ mixedStrideTest N ps required forbidden s) ↔
    mixedStrideTest N ps required forbidden (inverseBatch N ps required) := by
  constructor
  · rintro ⟨s, _, _, full, base, avoid⟩
    exact ⟨full, dvd_refl _, fun d hd hit div => avoid d hd hit (dvd_trans div base)⟩
  · intro test
    have div := inverse_batch_target pos ps required
    exact ⟨_, Nat.pos_of_dvd_of_pos div pos, div, test⟩

def strideExclusions (N : ℕ) (ps ban : List ℕ) :=
  (ban.filter (fun d => decide (d ∣ Nat.fib N))).map (fun d => inverseStride N d ps)

def strideAllowed (b : ℕ) (gs : List ℕ) (s : ℕ) : Prop :=
  b ∣ s ∧ ∀ g ∈ gs, ¬ g ∣ s

theorem mixed_stride_exclusions (N s : ℕ) (ps req ban : List ℕ) :
    mixedStrideTest N ps req ban s ↔ (∀ d ∈ req, d ∣ Nat.fib N) ∧
    strideAllowed (inverseBatch N ps req) (strideExclusions N ps ban) s := by
  simp [mixedStrideTest, strideAllowed, strideExclusions]
  grind

noncomputable def strideTally (b : ℕ) (gs xs : List ℕ) : ℕ := by
  classical
  exact (xs.filter (fun s => decide (strideAllowed b gs s))).length

def strideCount (mass : ℕ → ℕ) (b : ℕ) : List ℕ → ℕ
  | [] => mass b
  | g::gs => strideCount mass b gs - strideCount mass (Nat.lcm b g) gs

theorem stride_tally_split (b g : ℕ) (gs xs : List ℕ) :
    strideTally b gs xs = strideTally b (g::gs) xs + strideTally (Nat.lcm b g) gs xs := by
  classical
  induction xs with
  | nil => simp [strideTally]
  | cons s ss ih =>
    unfold strideTally at *
    by_cases hb : b ∣ s <;> by_cases hg : g ∣ s <;> by_cases ht : ∀ v ∈ gs, ¬v ∣ s <;>
      simp_all [strideAllowed, Nat.lcm_dvd_iff] <;> omega

theorem stride_exclusion_count (mass : ℕ → ℕ) (xs gs : List ℕ)
    (base : ∀ b, mass b = strideTally b [] xs) (b : ℕ) :
    strideCount mass b gs = strideTally b gs xs := by
  induction gs generalizing b with
  | nil => exact base b
  | cons g gs ih =>
    simp only [strideCount, ih]
    have split := stride_tally_split b g gs xs
    omega

theorem stride_divisor_quotient {b : ℕ} (pos : 0<b) (m s : ℕ) :
    (b ∣ s ∧ s ∣ b*m) ↔ ∃! k : ℕ, k ∣ m ∧ s=b*k := by
  constructor
  · rintro ⟨⟨k,rfl⟩, h⟩
    exact ⟨k, ⟨(Nat.mul_dvd_mul_iff_left pos).mp h, rfl⟩, fun j hj =>
      (Nat.eq_of_mul_eq_mul_left pos hj.2).symm⟩
  · rintro ⟨k, ⟨h,rfl⟩, _⟩
    exact ⟨dvd_mul_right .., Nat.mul_dvd_mul_left b h⟩

end SequenceIdentities
