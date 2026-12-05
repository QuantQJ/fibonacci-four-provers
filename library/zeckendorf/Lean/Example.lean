import Mathlib

namespace FibonacciRepresentation

def value : List ℕ → ℕ
  | [] => 0
  | i :: xs => Nat.fib i + value xs

/-- The exclusive upper index is tightened by two positions after each choice. -/
def Bounded (top : ℕ) : List ℕ → Prop
  | [] => True
  | i :: xs => 2 ≤ i ∧ i < top ∧ Bounded (i-1) xs

def Canonical (xs : List ℕ) := ∃ top, Bounded top xs

private theorem widen {p q : ℕ} {xs : List ℕ} (h : Bounded p xs) (le : p ≤ q) : Bounded q xs := by
  cases xs with
  | nil => trivial
  | cons i xs => exact ⟨h.1, lt_of_lt_of_le h.2.1 le, h.2.2⟩

private theorem tighten {p q : ℕ} {xs : List ℕ} (h : Bounded p xs) (small : value xs < Nat.fib q) :
    Bounded q xs := by
  cases xs with
  | nil => trivial
  | cons i xs =>
    refine ⟨h.1, ?_, h.2.2⟩
    by_contra! bad
    have := Nat.fib_mono bad
    simp only [value] at small
    omega

theorem value_bound {top : ℕ} {xs : List ℕ} (pos : 0 < top) (h : Bounded top xs) :
    value xs < Nat.fib top := by
  induction xs generalizing top with
  | nil => exact Nat.fib_pos.mpr pos
  | cons i xs ih =>
    obtain ⟨lo,hi,tail⟩ := h
    have bound := ih (by omega : 0 < i-1) tail
    have step := Nat.fib_add_one (by omega : i ≠ 0)
    have mono := Nat.fib_mono (show i+1 ≤ top by omega)
    simp only [value]
    omega

theorem head_interval {i : ℕ} {xs : List ℕ} (h : Canonical (i::xs)) :
    Nat.fib i ≤ value (i::xs) ∧ value (i::xs) < Nat.fib (i+1) := by
  obtain ⟨_,lo,_,tail⟩ := h
  exact ⟨Nat.le_add_right _ _, value_bound (by omega) ⟨lo, by omega, tail⟩⟩

/-- Consider the indices width+1 down to 2. -/
def greedy : ℕ → ℕ → List ℕ
  | 0, _ => []
  | w+1, n =>
    if Nat.fib (w+2) ≤ n then (w+2) :: greedy w (n-Nat.fib (w+2)) else greedy w n

theorem greedy_bounded (w n : ℕ) (small : n < Nat.fib (w+2)) :
    Bounded (w+2) (greedy w n) ∧ value (greedy w n) = n := by
  induction w generalizing n with
  | zero =>
    have : n=0 := by simpa using small
    exact ⟨trivial, this.symm⟩
  | succ w ih =>
    rw [greedy]
    split_ifs with hit
    · let r := n-Nat.fib (w+2)
      have step : Nat.fib (w+1+2) = Nat.fib (w+1) + Nat.fib (w+2) := Nat.fib_add_two
      have rem : r < Nat.fib (w+1) := by dsimp [r]; omega
      obtain ⟨hb,hv⟩ := ih r (lt_of_lt_of_le rem Nat.fib_le_fib_succ)
      have trimmed : Bounded (w+1) (greedy w r) := tighten hb (by rw [hv]; exact rem)
      exact ⟨⟨by omega, by omega, trimmed⟩, by change Nat.fib (w+2) + value (greedy w r) = n; rw [hv]; dsimp [r]; omega⟩
    · obtain ⟨hb,hv⟩ := ih n (by omega)
      exact ⟨widen hb (by omega), hv⟩

/-- Scan consecutive weights upwards until reaching the first excluded weight. -/
def seek : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, w, _, _, _ => w
  | fuel+1, w, a, b, n => if n < a then w else seek fuel (w+1) b (a+b) n

def cutoff (n : ℕ) := seek (n+1) 0 1 2 n

private theorem seek_spec (fuel w n : ℕ) (enough : n < Nat.fib (w+2) + fuel)
    (prev : w=0 ∨ Nat.fib (w+1) ≤ n) :
    let c := seek fuel w (Nat.fib (w+2)) (Nat.fib (w+3)) n
    n < Nat.fib (c+2) ∧ (c=0 ∨ Nat.fib (c+1) ≤ n) := by
  induction fuel generalizing w with
  | zero => exact ⟨by simpa [seek] using enough, prev⟩
  | succ fuel ih =>
    simp only [seek]
    split_ifs with stop
    · exact ⟨stop, prev⟩
    · have grow := Nat.fib_lt_fib_succ (show 2 ≤ w+2 by omega)
      have step : Nat.fib ((w+1)+3) = Nat.fib (w+2) + Nat.fib (w+3) := Nat.fib_add_two
      rw [← step]
      apply ih (w+1)
      · change n < Nat.fib (w+2+1) + fuel
        omega
      · exact Or.inr (Nat.le_of_not_gt stop)

theorem cutoff_spec (n : ℕ) : n < Nat.fib (cutoff n+2) ∧ (cutoff n=0 ∨ Nat.fib (cutoff n+1) ≤ n) :=
  seek_spec (n+1) 0 n (by simp; omega) (Or.inl rfl)

def encode (n : ℕ) := greedy (cutoff n) n

theorem value_encode (n : ℕ) : value (encode n) = n := (greedy_bounded _ _ (cutoff_spec n).1).2
theorem encode_canonical (n : ℕ) : Canonical (encode n) :=
  ⟨_, (greedy_bounded _ _ (cutoff_spec n).1).1⟩

def lexLess : List ℕ → List ℕ → Prop
  | [], ys => ys ≠ []
  | _::_, [] => False
  | i::xs, j::ys => i<j ∨ (i=j ∧ lexLess xs ys)

private theorem smaller_head {i j : ℕ} {xs ys : List ℕ} (h : Canonical (i::xs)) (lt : i<j) :
    value (i::xs) < value (j::ys) := by
  have hi := (head_interval h).2
  have mono := Nat.fib_mono (show i+1 ≤ j by omega)
  simp only [value] at *
  omega

theorem lex_order {xs ys : List ℕ} (hx : Canonical xs) (hy : Canonical ys) :
    lexLess xs ys ↔ value xs < value ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [lexLess, value]
    | cons j ys =>
      obtain ⟨_,lo,_,_⟩ := hy
      have pos := Nat.fib_pos.mpr (show 0<j by omega)
      simp [lexLess, value]; omega
  | cons i xs ih =>
    cases ys with
    | nil => simp [lexLess, value]
    | cons j ys =>
      rcases lt_trichotomy i j with lt | eq | gt
      · simp [lexLess, lt, smaller_head hx lt]
      · subst j
        obtain ⟨_,_,_,tx⟩ := hx
        obtain ⟨_,_,_,ty⟩ := hy
        simpa [lexLess, value] using ih ⟨_,tx⟩ ⟨_,ty⟩
      · have rev := smaller_head (ys := xs) hy gt
        simp [lexLess, Nat.not_lt_of_ge gt.le, ne_of_gt gt, Nat.not_lt_of_ge rev.le]

private theorem lex_total (xs ys : List ℕ) : xs=ys ∨ lexLess xs ys ∨ lexLess ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lexLess]
  | cons i xs ih =>
    cases ys with
    | nil => simp [lexLess]
    | cons j ys =>
      rcases lt_trichotomy i j with lt | eq | gt
      · exact Or.inr (Or.inl (Or.inl lt))
      · subst j; simpa [lexLess] using ih ys
      · exact Or.inr (Or.inr (Or.inl gt))

theorem value_injective {xs ys : List ℕ} (hx : Canonical xs) (hy : Canonical ys)
    (eq : value xs = value ys) : xs=ys := by
  rcases lex_total xs ys with h | h | h
  · exact h
  · have := (lex_order hx hy).mp h; omega
  · have := (lex_order hy hx).mp h; omega

theorem encode_value {xs : List ℕ} (h : Canonical xs) : encode (value xs) = xs :=
  value_injective (encode_canonical _) h (value_encode _)

theorem zeckendorf_unique (n : ℕ) : ∃! xs, Canonical xs ∧ value xs = n := by
  exact ⟨encode n, ⟨encode_canonical n, value_encode n⟩,
    fun xs ⟨h,v⟩ => value_injective h (encode_canonical n) (v.trans (value_encode n).symm)⟩

theorem encode_hundred : encode 100 = [11,6,4] := by decide

theorem bounded_iff {xs : List ℕ} (h : Canonical xs) {top : ℕ} (pos : 0 < top) :
    Bounded top xs ↔ value xs < Nat.fib top := by
  obtain ⟨_,hb⟩ := h
  exact ⟨value_bound pos, tighten hb⟩

theorem greedy_value (w : ℕ) {xs : List ℕ} (h : Bounded (w+2) xs) :
    greedy w (value xs) = xs := by
  obtain ⟨hb,hv⟩ := greedy_bounded w (value xs) (value_bound (by omega) h)
  exact value_injective ⟨_,hb⟩ ⟨_,h⟩ hv

def enumerate (w : ℕ) : List (List ℕ) := (List.range (Nat.fib (w+2))).map encode

theorem enumeration_spec (w : ℕ) (xs : List ℕ) : xs ∈ enumerate w ↔ Bounded (w+2) xs := by
  simp only [enumerate, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n,small,rfl⟩
    exact (bounded_iff (encode_canonical n) (by omega)).2 (by simpa only [value_encode] using small)
  · intro h
    exact ⟨value xs, value_bound (by omega) h, encode_value ⟨_,h⟩⟩

theorem enumeration_count (w : ℕ) :
    (enumerate w).Nodup ∧ (enumerate w).length = Nat.fib (w+2) := by
  have inj : Function.Injective encode := fun _ _ h => by simpa only [value_encode] using congrArg value h
  exact ⟨List.Nodup.map inj List.nodup_range, by simp [enumerate]⟩


theorem encode_prefix (w n : ℕ) (small : n < Nat.fib (w+1)) :
    encode (Nat.fib (w+2)+n) = (w+2)::encode n := by
  have tail := (bounded_iff (encode_canonical n) (by omega : 0<w+1)).mpr (by rwa [value_encode])
  have can : Canonical ((w+2)::encode n) := ⟨w+3, by exact ⟨by omega,by omega,tail⟩⟩
  simpa only [value,value_encode] using encode_value can

theorem enumeration_split (w : ℕ) :
    enumerate (w+2) = enumerate (w+1) ++ (enumerate w).map (List.cons (w+3)) := by
  have step : Nat.fib (w+2+2) = Nat.fib (w+3) + Nat.fib (w+2) := by
    rw [@Nat.fib_add_two (w+2),Nat.add_comm]
  simp only [enumerate,step,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro n mem
  exact encode_prefix (w+1) n (List.mem_range.mp mem)

def weightCount (w k : ℕ) := (enumerate w).countP (fun xs => xs.length == k)

theorem weight_step (w k : ℕ) :
    weightCount (w+2) (k+1) = weightCount (w+1) (k+1) + weightCount w k := by
  simp [weightCount,enumeration_split w,Function.comp_def]

theorem weight_zero (w : ℕ) : weightCount w 0 = 1 := by
  induction w using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more w _ ih =>
    simpa [weightCount,enumeration_split w,Function.comp_def] using ih

theorem weight_binomial (w k : ℕ) : weightCount w k = (w+1-k).choose k := by
  induction w using Nat.twoStepInduction generalizing k with
  | zero => cases k with
    | zero => decide
    | succ k => rw [Nat.sub_eq_zero_of_le (by omega)]; simp [weightCount, show enumerate 0 = [[]] by decide]
  | one => cases k with
    | zero => decide
    | succ k => cases k with
      | zero => decide
      | succ k => rw [Nat.sub_eq_zero_of_le (by omega)]; simp [weightCount, show enumerate 1 = [[],[2]] by decide]
  | more w ih j =>
    cases k with
    | zero => simp [weight_zero]
    | succ k =>
      rw [weight_step,j,ih]
      by_cases cap : k ≤ w+1
      · have a : w+2+1-(k+1)=(w+1-k)+1 := by omega
        have b : w+1+1-(k+1)=w+1-k := by omega
        rw [a,b,Nat.choose_succ_succ',Nat.add_comm]
      · have a : w+1-k=0 := by omega
        have b : w+1+1-(k+1)=0 := by omega
        have c : w+2+1-(k+1)=0 := by omega
        have p : 0<k := by omega
        simp [a,b,c,Nat.choose_eq_zero_of_lt p]

theorem weight_possible (w k : ℕ) : 0 < weightCount w k ↔ 2*k ≤ w+1 := by
  rw [weight_binomial]
  constructor
  · intro pos
    by_contra! bad
    have := Nat.choose_eq_zero_of_lt (show w+1-k < k by omega)
    omega
  · intro h
    exact Nat.choose_pos (by omega)

def totalWeight (w : ℕ) := ((enumerate w).map List.length).sum

private theorem sum_succ (xs : List ℕ) : (xs.map Nat.succ).sum = xs.sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; omega

theorem total_weight_step (w : ℕ) :
    totalWeight (w+2) = totalWeight (w+1)+totalWeight w+Nat.fib (w+2) := by
  have eq : ((enumerate w).map (fun xs => (xs.length+1))).sum =
      totalWeight w + Nat.fib (w+2) := by
    simpa only [List.map_map,Function.comp_def,List.length_map,(enumeration_count w).2,totalWeight] using
      sum_succ ((enumerate w).map List.length)
  simpa [totalWeight,enumeration_split w,List.map_map,Function.comp_def,Nat.add_assoc] using
    congrArg (fun z => totalWeight (w+1)+z) eq

theorem total_weight_formula (w : ℕ) :
    5*totalWeight w = (2*w+2)*Nat.fib w + w*Nat.fib (w+1) := by
  induction w using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more w a b =>
    rw [total_weight_step, @Nat.fib_add_two (w+1), @Nat.fib_add_two w]
    rw [@Nat.fib_add_two w] at b
    nlinarith


/-- Total number of summands used by 0 through n-1. -/
def cumulative (n : ℕ) := ((List.range n).map (fun j => (encode j).length)).sum

theorem cumulative_block (w n : ℕ) (fits : n ≤ Nat.fib (w+1)) :
    cumulative (Nat.fib (w+2)+n) = totalWeight w + cumulative n + n := by
  have eq : ((List.range n).map (fun j => (encode (Nat.fib (w+2)+j)).length)) =
      ((List.range n).map (fun j => (encode j).length)).map Nat.succ := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j mem
    rw [encode_prefix w j (lt_of_lt_of_le (List.mem_range.mp mem) fits)]
    rfl
  simp only [cumulative,List.range_add,List.map_append,List.map_map,Function.comp_def,List.sum_append]
  rw [eq,sum_succ,List.length_map,List.length_range]
  simp [totalWeight,enumerate,List.map_map,Function.comp_def,Nat.add_assoc]

/-- Digits to the left of the current index are already fixed. -/
def digitSum (seen : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::xs =>
    let w := i-2
    ((2*w+2)*Nat.fib w + w*Nat.fib (w+1))/5 + seen*Nat.fib i + digitSum (seen+1) xs

theorem digit_sum_correct (xs : List ℕ) (can : Canonical xs) (seen : ℕ) :
    digitSum seen xs = cumulative (value xs) + seen*value xs := by
  induction xs generalizing seen with
  | nil => simp [digitSum,cumulative,value]
  | cons i xs ih =>
    obtain ⟨top,lo,_,tail⟩ := can
    let w := i-2
    have idx : w+2=i := by dsimp [w]; omega
    have bound := value_bound (by omega : (0 : ℕ) < i - 1) tail
    have fits : value xs ≤ Nat.fib (w+1) := by
      rw [show w+1=i-1 by omega]; exact bound.le
    have form := total_weight_formula w
    change ((2*w+2)*Nat.fib w+w*Nat.fib (w+1))/5 + seen*Nat.fib i + digitSum (seen+1) xs =
      cumulative (Nat.fib i+value xs) + seen*(Nat.fib i+value xs)
    rw [← form,Nat.mul_div_cancel_left _ (by decide : 0<5),ih ⟨_,tail⟩,← idx,cumulative_block w _ fits]
    ring

theorem cumulative_from_digits (n : ℕ) : digitSum 0 (encode n) = cumulative n := by
  simpa [value_encode] using digit_sum_correct (encode n) (encode_canonical n) 0


theorem maximal_weight_counts (m : ℕ) :
    weightCount (2*m) m=m+1 ∧ weightCount (2*m+1) (m+1)=1 := by
  simp only [weight_binomial,show 2*m+1-m=m+1 by omega,
    show 2*m+1+1-(m+1)=m+1 by omega,Nat.choose_succ_self_right,Nat.choose_self,and_self]

theorem cumulative_hundred : cumulative 100 = 261 := by
  rw [← cumulative_from_digits,encode_hundred]
  decide


/-- Sum the monomials z^k contributed by representations with k summands. -/
def evaluate (z : ℤ) (rows : List (List ℕ)) := (rows.map (fun xs => z^xs.length)).sum
def prefixEval (z : ℤ) (n : ℕ) := evaluate z ((List.range n).map encode)

private theorem eval_append (z : ℤ) (a b : List (List ℕ)) :
    evaluate z (a++b) = evaluate z a + evaluate z b := by simp [evaluate]

theorem eval_prepend (z : ℤ) (i : ℕ) (rows : List (List ℕ)) :
    evaluate z (rows.map (List.cons i)) = z * evaluate z rows := by
  induction rows with
  | nil => simp [evaluate]
  | cons xs rows ih =>
    simp only [List.map_cons,evaluate,List.sum_cons,List.length_cons,pow_succ] at ih ⊢
    rw [ih]; ring

def widthPoly (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1+z
  | w+2 => widthPoly z (w+1) + z*widthPoly z w

theorem width_polynomial (z : ℤ) (w : ℕ) : evaluate z (enumerate w) = widthPoly z w := by
  induction w using Nat.twoStepInduction with
  | zero => simp [show enumerate 0=[[]] by decide,evaluate,widthPoly]
  | one => simp [show enumerate 1=[[],[2]] by decide,evaluate,widthPoly]
  | more w a b => rw [enumeration_split,eval_append,eval_prepend,a,b,widthPoly]

theorem prefix_rows_block (w n : ℕ) (fits : n≤Nat.fib (w+1)) :
    (List.range (Nat.fib (w+2)+n)).map encode =
      enumerate w ++ ((List.range n).map encode).map (List.cons (w+2)) := by
  have eq : ((List.range n).map (fun j => encode (Nat.fib (w+2)+j))) =
      ((List.range n).map encode).map (List.cons (w+2)) := by
    rw [List.map_map]; apply List.map_congr_left
    intro j mem
    exact encode_prefix w j (lt_of_lt_of_le (List.mem_range.mp mem) fits)
  simpa only [List.range_add,List.map_append,List.map_map,enumerate,Function.comp_def] using
    congrArg ((List.range (Nat.fib (w+2))).map encode ++ ·) eq

theorem prefix_polynomial_block (z : ℤ) (w n : ℕ) (fits : n≤Nat.fib (w+1)) :
    prefixEval z (Nat.fib (w+2)+n) = widthPoly z w + z*prefixEval z n := by
  simp only [prefixEval,prefix_rows_block w n fits,eval_append,eval_prepend,width_polynomial]

def digitEval (z : ℤ) : List ℕ → ℤ
  | [] => 0
  | i::xs => widthPoly z (i-2) + z*digitEval z xs

theorem digit_eval_correct (z : ℤ) (xs : List ℕ) (can : Canonical xs) :
    digitEval z xs = prefixEval z (value xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨top,lo,_,tail⟩ := can
    have idx : i-2+2=i := by omega
    have fits := value_bound (by omega : (0:ℕ) < i - 1) tail
    have bound : value xs ≤ Nat.fib (i-2+1) := by rw [show i-2+1=i-1 by omega]; exact fits.le
    have eq := prefix_polynomial_block z (i-2) (value xs) bound
    rw [idx] at eq
    simpa only [digitEval,value,ih ⟨_,tail⟩] using eq.symm

theorem prefix_from_digits (z : ℤ) (n : ℕ) : prefixEval z n = digitEval z (encode n) := by
  simpa only [value_encode] using (digit_eval_correct z _ (encode_canonical n)).symm

def evenBelow (n : ℕ) := ((List.range n).map encode).countP (fun xs => xs.length%2 == 0)
private theorem signed_count (rows : List (List ℕ)) :
    evaluate (-1) rows = 2*(rows.countP (fun xs => xs.length%2 == 0) : ℤ)-rows.length := by
  induction rows with
  | nil => decide
  | cons xs rows ih =>
    change (-1:ℤ)^xs.length + evaluate (-1) rows = _
    rw [ih]
    rcases Nat.even_or_odd xs.length with ⟨k,h⟩ | ⟨k,h⟩
    · simp [h,← two_mul,pow_mul]; ring
    · simp [h,pow_succ,pow_mul]; ring

theorem parity_difference (n : ℕ) : prefixEval (-1) n = 2*(evenBelow n : ℤ)-n := by
  simpa [prefixEval,evenBelow] using signed_count ((List.range n).map encode)

theorem parity_shift_three (w : ℕ) : widthPoly (-1) (w+3) = -widthPoly (-1) w := by
  change widthPoly (-1) (w+2) + (-1)*widthPoly (-1) (w+1) = _
  change (widthPoly (-1) (w+1)+(-1)*widthPoly (-1) w) + (-1)*widthPoly (-1) (w+1) = _
  ring

theorem parity_period_six (w : ℕ) : widthPoly (-1) (w+6) = widthPoly (-1) w := by
  rw [show w+6=w+3+3 by omega,parity_shift_three,parity_shift_three,neg_neg]

def phase (w : ℕ) : ℤ := match w%6 with
  | 0 | 5 => 1
  | 2 | 3 => -1
  | _ => 0

theorem parity_cycle (w : ℕ) : widthPoly (-1) w = phase w := by
  have fold (r k : ℕ) : widthPoly (-1) (r+6*k) = widthPoly (-1) r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,parity_period_six,ih]
  have eq := fold (w%6) (w/6)
  rw [Nat.mod_add_div] at eq
  rw [eq]; unfold phase
  have bound := Nat.mod_lt w (by decide : 0<6)
  generalize w%6 = r at *
  interval_cases r <;> decide

theorem fibonacci_parity_balance (w : ℕ) :
    2*(evenBelow (Nat.fib (w+2)) : ℤ) - Nat.fib (w+2) = phase w := by
  rw [← parity_difference,← parity_cycle,← width_polynomial]; rfl

private theorem phase_bound (w : ℕ) : |phase w|≤1 := by
  unfold phase; split <;> decide

theorem parity_digit_bound (xs : List ℕ) : |digitEval (-1) xs| ≤ (xs.length : ℤ) := by
  induction xs with
  | nil => decide
  | cons i xs ih =>
    simp only [digitEval,parity_cycle,neg_one_mul,List.length_cons,Nat.cast_succ]
    calc |phase (i-2) + -digitEval (-1) xs| ≤ |phase (i-2)| + |-digitEval (-1) xs| := abs_add_le _ _
         _ ≤ _ := by rw [abs_neg]; linarith [phase_bound (i-2)]

theorem prefix_parity_bound (n : ℕ) : |2*(evenBelow n : ℤ)-n| ≤ ((encode n).length : ℤ) := by
  rw [← parity_difference,prefix_from_digits]; exact parity_digit_bound _

/-- Each new pair is three indices apart and lies above the old pairs. -/
def parityChain (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => (6*m+b+3)::(6*m+b)::parityChain b m

theorem parity_chain_valid (b m : ℕ) (base : 2≤b) :
    Bounded (6*m+b-1) (parityChain b m) ∧ (parityChain b m).length=2*m := by
  induction m with
  | zero => exact ⟨trivial,rfl⟩
  | succ m ih =>
    obtain ⟨tail,len⟩ := ih
    refine ⟨⟨by omega,by omega,by omega,by omega,tail⟩,?_⟩
    simp [parityChain,len]; omega

theorem parity_chain_values (m : ℕ) :
    digitEval (-1) (parityChain 5 m) = 2*(m:ℤ) ∧ digitEval (-1) (parityChain 2 m) = -2*(m:ℤ) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have a : (6*m+5+3-2)%6=0 := by omega
    have b : (6*m+5-2)%6=3 := by omega
    have d : (6*m+2-2)%6=0 := by omega
    simp only [parityChain,digitEval,parity_cycle,phase,a,b,d,ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring

theorem parity_bound_attained (m : ℕ) :
    ∃ a b : ℕ, (encode a).length=2*m ∧ (encode b).length=2*m ∧
      2*(evenBelow a : ℤ)-a=2*(m:ℤ) ∧ 2*(evenBelow b : ℤ)-b= -2*(m:ℤ) := by
  obtain ⟨ha,la⟩ := parity_chain_valid 5 m (by decide)
  obtain ⟨hb,lb⟩ := parity_chain_valid 2 m (by decide)
  have ea := encode_value (show Canonical (parityChain 5 m) from ⟨_,ha⟩)
  have eb := encode_value (show Canonical (parityChain 2 m) from ⟨_,hb⟩)
  refine ⟨value (parityChain 5 m),value (parityChain 2 m),?_,?_,?_⟩
  · rwa [ea]
  · rwa [eb]
  · simpa only [← parity_difference,prefix_from_digits,ea,eb] using parity_chain_values m

theorem parity_extend {xs : List ℕ} (h : Canonical xs) (s : ℤ) (hs : -1 ≤ s ∧ s ≤ 1) :
    ∃ i, Canonical (i::xs) ∧ digitEval (-1) (i::xs) = s - digitEval (-1) xs := by
  obtain ⟨cap,hcap⟩ := h
  have step (r : ℕ) (hr : phase (6*cap+r) = s) :
      ∃ i, Canonical (i::xs) ∧ digitEval (-1) (i::xs) = s - digitEval (-1) xs := by
    let i := 6*cap+r+2
    refine ⟨i,⟨i+1,by dsimp [i]; omega,by omega,widen hcap (by dsimp [i]; omega)⟩,?_⟩
    simp [i,digitEval,parity_cycle,hr,sub_eq_add_neg]
  obtain ⟨lo,hi⟩ := hs
  interval_cases s
  · apply step 2; simp [phase,Nat.add_mod]
  · apply step 1; simp [phase,Nat.add_mod]
  · apply step 0; simp [phase]

theorem parity_digit_spectrum (k : ℕ) (d : ℤ) (lo : -(k:ℤ) ≤ d) (hi : d ≤ k) :
    ∃ xs, Canonical xs ∧ xs.length = k ∧ digitEval (-1) xs = d := by
  induction k generalizing d with
  | zero =>
    refine ⟨[],⟨0,trivial⟩,rfl,?_⟩; change 0=d; omega
  | succ k ih =>
    let s : ℤ := if d<0 then -1 else if 0<d then 1 else 0
    have hs : -1 ≤ s ∧ s ≤ 1 := by dsimp [s]; split_ifs <;> omega
    have left : -(k:ℤ) ≤ s-d := by dsimp [s]; split_ifs <;> omega
    have right : s-d ≤ (k:ℤ) := by dsimp [s]; split_ifs <;> omega
    obtain ⟨xs,h,len,val⟩ := ih (s-d) left right
    obtain ⟨i,valid,eq⟩ := parity_extend h s hs
    exact ⟨i::xs,valid,by simp [len],by rw [eq,val]; ring⟩

theorem prefix_parity_spectrum (k : ℕ) (d : ℤ) :
    (∃ n, (encode n).length = k ∧ 2*(evenBelow n : ℤ)-n = d) ↔ |d| ≤ (k:ℤ) := by
  constructor
  · rintro ⟨n,len,rfl⟩; simpa only [← len] using prefix_parity_bound n
  · intro bound
    obtain ⟨xs,h,len,eq⟩ := parity_digit_spectrum k d (abs_le.mp bound).1 (abs_le.mp bound).2
    refine ⟨value xs,?_,?_⟩
    · simpa only [encode_value h] using len
    · simpa only [← parity_difference,prefix_from_digits,encode_value h] using eq

def countBefore (n k : ℕ) := ((List.range n).map encode).countP (fun xs => xs.length == k)

theorem count_block (w n k : ℕ) (fits : n ≤ Nat.fib (w+1)) :
    countBefore (Nat.fib (w+2)+n) k = (w+1-k).choose k +
      match k with | 0 => 0 | j+1 => countBefore n j := by
  rw [← weight_binomial]; cases k <;>
    simp [countBefore,prefix_rows_block w n fits,weightCount,Function.comp_def]

def digitCount : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i::xs, k => (i-2+1-k).choose k + match k with | 0 => 0 | j+1 => digitCount xs j

theorem digit_count_correct (xs : List ℕ) (valid : Canonical xs) (k : ℕ) :
    digitCount xs k = countBefore (value xs) k := by
  induction xs generalizing k with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨_,lo,_,tail⟩ := valid
    have fits := value_bound (by omega : (0:ℕ) < i - 1) tail
    have bound : value xs ≤ Nat.fib (i-2+1) := by rw [show i-2+1=i-1 by omega]; exact fits.le
    have eq := count_block (i-2) (value xs) k bound
    rw [show i-2+2=i by omega] at eq
    cases k <;> simpa only [digitCount,value,ih ⟨_,tail⟩] using eq.symm

theorem count_from_digits (n k : ℕ) : countBefore n k = digitCount (encode n) k := by
  simpa only [value_encode] using (digit_count_correct _ (encode_canonical n) k).symm

theorem count_hundred :
    (List.range 6).map (countBefore 100) = [1,10,33,40,15,1] := by
  rw [show countBefore 100 = digitCount [11,6,4] by funext k; rw [count_from_digits,encode_hundred]]
  decide

theorem count_next (n k : ℕ) :
    countBefore (n+1) k = countBefore n k + if (encode n).length = k then 1 else 0 := by
  by_cases h : (encode n).length = k <;> simp [countBefore,List.range_succ,h]

theorem count_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) : countBefore a k ≤ countBefore b k := by
  induction h with
  | refl => rfl
  | step _ ih => rw [count_next]; omega

theorem count_strict {a b k : ℕ} (h : a < b) (hit : (encode a).length=k) :
    countBefore a k < countBefore b k := by
  have next := count_mono h k
  simp only [count_next,hit,ite_true] at next; omega

private theorem rank_exists (n k r : ℕ) (hr : r < countBefore n k) :
    ∃ a, a < n ∧ (encode a).length=k ∧ countBefore a k=r := by
  induction n with
  | zero => simp [countBefore] at hr
  | succ n ih =>
    by_cases h : r < countBefore n k
    · obtain ⟨a,lo,ha,ra⟩ := ih h
      exact ⟨a,by omega,ha,ra⟩
    · rw [count_next] at hr
      split_ifs at hr with hit
      · exact ⟨n,by omega,hit,by omega⟩
      · omega

theorem rank_unique (n k r : ℕ) :
    r < countBefore n k ↔ ∃! a, a < n ∧ (encode a).length=k ∧ countBefore a k=r := by
  constructor
  · intro hr
    obtain ⟨a,lo,ha,ra⟩ := rank_exists n k r hr
    refine ⟨a,⟨lo,ha,ra⟩,?_⟩
    rintro b ⟨_,hb,rb⟩
    rcases lt_trichotomy b a with lt|eq|gt
    · have := count_strict lt hb; omega
    · exact eq
    · have := count_strict gt ha; omega
  · rintro ⟨a,⟨lo,ha,rfl⟩,_⟩
    exact count_strict lo ha

theorem count_fibonacci (w k : ℕ) : countBefore (Nat.fib (w+2)) k = (w+1-k).choose k :=
  weight_binomial w k

/-- The largest index has position xs.length+1 when counting from the smallest. -/
def combRank : List ℕ → ℕ
  | [] => 0
  | i::xs => (i-2-xs.length).choose (xs.length+1) + combRank xs

theorem combinadic_sum (xs : List ℕ) : digitCount xs xs.length = combRank xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [digitCount,combRank,ih]

theorem combinadic_rank (xs : List ℕ) (valid : Canonical xs) :
    countBefore (value xs) xs.length = combRank xs := by
  rw [← digit_count_correct xs valid,combinadic_sum]

/-- Decode a zero-based rank within width w and summand count k. -/
def unrank : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, k, _ => if k=0 then 0 else 1
  | w+2, k, r =>
    let split := (w+2-k).choose k
    if r < split then unrank (w+1) k r
    else Nat.fib (w+3) + unrank w (k-1) (r-split)

theorem unrank_inverse (w n k : ℕ) (small : n < Nat.fib (w+2)) (hit : (encode n).length=k) :
    unrank w k (countBefore n k) = n := by
  induction w using Nat.twoStepInduction generalizing n k with
  | zero => simp at small; subst n; rfl
  | one =>
    have hn : n<2 := small
    interval_cases n <;> subst k <;> decide
  | more w low high =>
    let pivot := Nat.fib (w+3)
    let split := (w+2-k).choose k
    have cuts : countBefore pivot k=split := count_fibonacci (w+1) k
    by_cases lt : n < pivot
    · have rlt : countBefore n k < split := cuts ▸ count_strict lt hit
      change (if countBefore n k < split then _ else _) = _
      simp only [rlt,ite_true]; exact high n k lt hit
    · let t := n-pivot
      have eq : n=pivot+t := by dsimp [t]; omega
      have step : Nat.fib (w+2+2)=pivot+Nat.fib (w+2) := by
        dsimp [pivot]; rw [@Nat.fib_add_two (w+2),Nat.add_comm]
      have bound : t < Nat.fib (w+2) := by omega
      have dig : encode n = (w+3)::encode t := eq ▸ encode_prefix (w+1) t bound
      have len : (encode t).length+1=k := by simpa only [dig,List.length_cons] using hit
      have rank : countBefore n k = split + countBefore t (k-1) := by
        rw [eq]; have block := count_block (w+1) t k bound.le
        cases k <;> simp_all only [reduceCtorEq,Nat.add_sub_cancel,split,pivot]
      have skip : ¬countBefore n k < split := by omega
      change (if countBefore n k < split then _ else _) = _
      simp only [skip,ite_false]; rw [show countBefore n k-split=countBefore t (k-1) by omega]
      exact (congrArg (pivot + ·) (low t (k-1) bound (by omega))).trans eq.symm

def selectBefore (n k r : ℕ) : Option ℕ :=
  if r < digitCount (encode n) k then some (unrank (cutoff n) k r) else none

theorem select_spec (n k r a : ℕ) :
    selectBefore n k r = some a ↔ a<n ∧ (encode a).length=k ∧ countBefore a k=r := by
  unfold selectBefore; rw [← count_from_digits]
  by_cases hr : r < countBefore n k
  · obtain ⟨x,⟨lt,hx,rx⟩,uniq⟩ := (rank_unique n k r).mp hr
    have inv := unrank_inverse (cutoff n) x k (lt_trans lt (cutoff_spec n).1) hx
    rw [rx] at inv
    simp only [hr,ite_true,inv,Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨lt,hx,rx⟩
    · intro h; exact (uniq a h).symm
  · constructor
    · intro h; simp [hr] at h
    · rintro ⟨lt,hx,rfl⟩; exact (hr (count_strict lt hx)).elim

theorem select_out_of_range (n k r : ℕ) :
    selectBefore n k r = none ↔ countBefore n k ≤ r := by
  simp [selectBefore,← count_from_digits]

theorem select_hundred :
    selectBefore 100 3 0=some 12 ∧ selectBefore 100 3 39=some 99 ∧ selectBefore 100 3 40=none := by
  decide

theorem value_append (xs ys : List ℕ) : value (xs ++ ys) = value xs + value ys := by
  induction xs with
  | nil => simp [value]
  | cons i xs ih => simp [value,ih,Nat.add_assoc]

theorem prefix_tail_bound (xs ys : List ℕ) (i t : ℕ) :
    Bounded t ((xs ++ [i]) ++ ys) ↔ Bounded t (xs ++ [i]) ∧ Bounded (i-1) ys := by
  induction xs generalizing t with
  | nil => simp [Bounded,and_assoc]
  | cons j xs ih => simp only [List.cons_append, Bounded, ih, and_assoc]

private theorem last_index_min (xs : List ℕ) (i t : ℕ) (h : Bounded t (xs ++ [i])) : 2 ≤ i := by
  induction xs generalizing t with
  | nil => exact h.1
  | cons j xs ih => exact ih _ h.2.2

theorem prefix_completion (xs : List ℕ) (i r : ℕ) (h : Canonical (xs ++ [i]))
    (small : r < Nat.fib (i-1)) :
    encode (value (xs ++ [i])+r) = (xs ++ [i]) ++ encode r := by
  obtain ⟨t,legal⟩ := h
  have pos := last_index_min xs i t legal
  have tail := (bounded_iff (encode_canonical r) (by omega : 0 < i-1)).2 (by simpa only [value_encode] using small)
  have full := (prefix_tail_bound xs (encode r) i t).2 ⟨legal,tail⟩
  simpa only [value_append, value_encode] using encode_value (show Canonical _ from ⟨t,full⟩)

theorem prefix_interval (xs : List ℕ) (i n : ℕ) (h : Canonical (xs ++ [i])) :
    (∃ ys, encode n = (xs ++ [i]) ++ ys) ↔
    value (xs ++ [i]) ≤ n ∧ n < value (xs ++ [i]) + Nat.fib (i-1) := by
  constructor
  · rintro ⟨ys,eq⟩
    obtain ⟨t,legal⟩ := encode_canonical n
    rw [eq] at legal
    obtain ⟨pre,tail⟩ := (prefix_tail_bound xs ys i t).1 legal
    have lo := last_index_min xs i t pre
    have small := value_bound (by omega : 0 < i-1) tail
    have sum := congrArg value eq
    rw [value_encode, value_append] at sum
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨encode (n-value (xs ++ [i])), ?_⟩
    have eq := prefix_completion xs i (n-value (xs ++ [i])) h (by omega)
    rwa [Nat.add_sub_of_le lo] at eq

theorem prefix_interval_example (n : ℕ) :
    (∃ ys, encode n = [11,6] ++ ys) ↔ 97 ≤ n ∧ n < 102 := by
  exact prefix_interval [11] 6 n ⟨12, by norm_num [Bounded]⟩

theorem prefix_count_shift (xs : List ℕ) (i r k : ℕ) (can : Canonical (xs ++ [i]))
    (fits : r ≤ Nat.fib (i-1)) :
    countBefore (value (xs ++ [i])+r) ((xs ++ [i]).length+k) =
      countBefore (value (xs ++ [i])) ((xs ++ [i]).length+k) + countBefore r k := by
  induction r with
  | zero => simp [countBefore]
  | succ r ih =>
    have small : r < Nat.fib (i-1) := by omega
    rw [Nat.add_succ, count_next, count_next r, ih small.le, prefix_completion xs i r can small]
    simp only [List.length_append, Nat.add_right_inj, Nat.add_assoc]

theorem prefix_weight_count (xs : List ℕ) (i k : ℕ) (can : Canonical (xs ++ [i])) :
    countBefore (value (xs ++ [i])+Nat.fib (i-1)) ((xs ++ [i]).length+k) =
      countBefore (value (xs ++ [i])) ((xs ++ [i]).length+k) + ((i-3)+1-k).choose k := by
  rw [prefix_count_shift xs i _ k can (by rfl)]
  obtain ⟨top,h⟩ := can
  have lo := last_index_min xs i top h
  have eq : Nat.fib (i-1) = Nat.fib ((i-3)+2) := by
    by_cases h : i = 2
    · subst i; decide
    · congr 1; omega
  rw [eq, count_fibonacci]

theorem prefix_select_shift (xs : List ℕ) (i k r a : ℕ) (can : Canonical (xs ++ [i]))
    (hit : selectBefore (Nat.fib (i-1)) k r = some a) :
    selectBefore (value (xs ++ [i])+Nat.fib (i-1)) ((xs ++ [i]).length+k)
      (countBefore (value (xs ++ [i])) ((xs ++ [i]).length+k)+r) = some (value (xs ++ [i])+a) := by
  obtain ⟨small, len, rank⟩ := (select_spec _ _ _ _).1 hit
  apply (select_spec _ _ _ _).2
  refine ⟨by omega, ?_, ?_⟩
  · rw [prefix_completion xs i a can small, List.length_append, len]
  · rw [prefix_count_shift xs i a k can small.le, rank]

end FibonacciRepresentation
