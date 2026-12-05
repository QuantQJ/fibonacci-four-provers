import Mathlib

namespace RecurrenceDeterminants

def Follows (p q : ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ n, u (n+2) = p*u (n+1) + q*u n

def det (u v : ℕ → ℤ) (n : ℕ) := u n*v (n+1) - u (n+1)*v n

def seq (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n+2 => seq a b n + seq a b (n+1)

abbrev fib := seq 0 1
abbrev lucas := seq 2 1

variable {p q : ℤ} {u v : ℕ → ℤ}

theorem det_step (hu : Follows p q u) (hv : Follows p q v) (n : ℕ) :
    det u v (n+1) = -q * det u v n := by
  unfold det
  rw [hu n, hv n]
  ring

theorem det_shift (hu : Follows p q u) (hv : Follows p q v) (n k : ℕ) :
    det u v (n+k) = (-q)^k * det u v n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, det_step hu hv, ih, pow_succ]
    ring

theorem det_initial (hu : Follows p q u) (hv : Follows p q v) (n : ℕ) :
    det u v n = (-q)^n * (u 0*v 1 - u 1*v 0) := by
  simpa [det] using det_shift hu hv 0 n

theorem det_zero_persists (hu : Follows p q u) (hv : Follows p q v)
    (n k : ℕ) (zero : det u v n = 0) : det u v (n+k) = 0 := by
  rw [det_shift hu hv, zero, mul_zero]

theorem cassini_general (hu : Follows p q u) (n : ℕ) :
    u n*u (n+2) - u (n+1)^2 = (-q)^n * (u 0*u 2 - u 1^2) := by
  have shifted : Follows p q (fun i => u (i+1)) := fun i => hu (i+1)
  simpa [det, pow_two] using det_initial hu shifted n

theorem quadratic_invariant (hu : Follows p q u) (n : ℕ) :
    u (n+1)^2 - p*u n*u (n+1) - q*(u n)^2 =
      (-q)^n * (u 1^2 - p*u 0*u 1 - q*(u 0)^2) := by
  have h := cassini_general hu n
  rw [hu n, hu 0] at h
  linear_combination -h

theorem seq_follows (a b : ℤ) : Follows 1 1 (seq a b) := by
  intro n
  simp [seq, add_comm]

theorem fib_cassini (n : ℕ) :
    fib n*fib (n+2) - fib (n+1)^2 = -((-1:ℤ)^n) := by
  simpa [fib, seq] using cassini_general (seq_follows 0 1) n

theorem lucas_cassini (n : ℕ) :
    lucas n*lucas (n+2) - lucas (n+1)^2 = 5*(-1:ℤ)^n := by
  have h := cassini_general (seq_follows 2 1) n
  norm_num [lucas, seq, mul_comm] at h ⊢
  exact h

theorem fib_lucas_det (n : ℕ) : det fib lucas n = -2*(-1:ℤ)^n := by
  simpa [fib, lucas, seq, mul_comm] using det_initial (seq_follows 0 1) (seq_follows 2 1) n

theorem docagne (m n : ℕ) :
    fib (m+n)*fib (n+1) - fib (m+n+1)*fib n = (-1:ℤ)^n * fib m := by
  have shifted : Follows 1 1 (fun i => fib (m+i)) := by
    intro i
    simpa [← Nat.add_assoc] using seq_follows 0 1 (m+i)
  simpa [det, ← Nat.add_assoc, fib, seq] using det_initial shifted (seq_follows 0 1) n

/-- An arbitrary gap in the two columns scales their adjacent determinant by F(r). -/
theorem det_gap (hu : Follows 1 1 u) (hv : Follows 1 1 v) (n r : ℕ) :
    u n*v (n+r) - u (n+r)*v n = fib r * det u v n := by
  induction r using Nat.twoStepInduction with
  | zero => simp [fib, seq]
  | one => simp [det, fib, seq]
  | more r ha hb =>
    simp only [← Nat.add_assoc] at hb
    rw [← Nat.add_assoc, hu (n+r), hv (n+r)]
    change _ = (fib r + fib (r+1)) * det u v n
    linear_combination ha + hb

theorem vajda (n i j : ℕ) :
    fib (n+i)*fib (n+j) - fib n*fib (n+i+j) = (-1:ℤ)^n * fib i * fib j := by
  have shifted : Follows 1 1 (fun k => fib (i+k)) := by
    intro k
    simpa [← Nat.add_assoc] using seq_follows 0 1 (i+k)
  have gap := det_gap shifted (seq_follows 0 1) n j
  simp only [det, ← Nat.add_assoc] at gap
  rw [docagne i n] at gap
  rw [Nat.add_comm n i]
  linear_combination gap

theorem catalan (n r : ℕ) :
    fib (n+r)^2 - fib n*fib (n+2*r) = (-1:ℤ)^n * fib r^2 := by
  have h := vajda n r r
  rw [show n+2*r = n+r+r by omega]
  linear_combination h

/-- With positive denominators, the sign compares c/d to a/b. -/
def cross (a b c d : ℤ) := b*c-a*d
def Inside (a b p q c d : ℤ) := 0 < cross a b p q ∧ 0 < cross p q c d
def Between (a b p q c d : ℤ) := Inside a b p q c d ∨ Inside c d p q a b

theorem neighbor_coordinates (a b c d p q : ℤ) (unit : cross a b c d=1) :
    p = a*cross p q c d + c*cross a b p q ∧ q = b*cross p q c d + d*cross a b p q := by
  unfold cross at *
  constructor
  · linear_combination -p*unit
  · linear_combination -q*unit

theorem neighbor_inverse (a b c d u v : ℤ) (unit : cross a b c d=1) :
    cross (a*u+c*v) (b*u+d*v) c d = u ∧ cross a b (a*u+c*v) (b*u+d*v) = v := by
  unfold cross at *
  constructor
  · linear_combination u*unit
  · linear_combination v*unit

theorem interval_parameterization (a b c d p q : ℤ) (unit : cross a b c d=1) :
    Inside a b p q c d ↔ ∃ u v : ℤ, 0<u ∧ 0<v ∧ p=a*u+c*v ∧ q=b*u+d*v := by
  constructor
  · rintro ⟨left,right⟩
    exact ⟨_,_,right,left,neighbor_coordinates a b c d p q unit⟩
  · rintro ⟨u,v,hu,hv,rfl,rfl⟩
    obtain ⟨r,l⟩ := neighbor_inverse a b c d u v unit
    exact ⟨by rwa [l], by rwa [r]⟩

theorem mediant_children (a b c d : ℤ) :
    cross a b (a+c) (b+d) = cross a b c d ∧ cross (a+c) (b+d) c d = cross a b c d := by
  unfold cross
  constructor <;> ring

theorem mediant_compare (a b c d p q : ℤ) :
    cross (a+c) (b+d) p q = cross a b p q - cross p q c d := by unfold cross; ring

theorem neighbor_minimum (a b c d p q : ℤ) (hb : 0<b) (hd : 0<d)
    (unit : cross a b c d=1) (inGap : Inside a b p q c d) :
    b+d≤q ∧ (q=b+d → p=a+c) := by
  obtain ⟨u,v,hu,hv,hp,hq⟩ := (interval_parameterization a b c d p q unit).mp inGap
  have hbu := mul_nonneg hb.le (show 0≤u-1 by omega)
  have hdv := mul_nonneg hd.le (show 0≤v-1 by omega)
  have bound : b+d≤q := by nlinarith
  refine ⟨bound, fun eq => ?_⟩
  have u1 : u=1 := by
    by_contra ne
    nlinarith [mul_pos hb (show 0<u-1 by omega)]
  have v1 : v=1 := by
    by_contra ne
    nlinarith [mul_pos hd (show 0<v-1 by omega)]
  simpa [u1,v1] using hp

private theorem oriented (a b c d p q : ℤ) (hb : 0<b) (hd : 0<d) (hq : 0<q)
    (inside : Inside a b p q c d) : 0<cross a b c d := by
  have eq : q*cross a b c d = b*cross p q c d + d*cross a b p q := by unfold cross; ring
  have prod : 0<q*cross a b c d := by rw [eq]; exact add_pos (mul_pos hb inside.2) (mul_pos hd inside.1)
  exact pos_of_mul_pos_right prod hq.le

theorem unsigned_minimum (a b c d p q : ℤ) (hb : 0<b) (hd : 0<d) (hq : 0<q)
    (unit : cross a b c d=1 ∨ cross a b c d= -1) (inside : Between a b p q c d) :
    b+d≤q ∧ (q=b+d → p=a+c) := by
  have swap : cross c d a b = -cross a b c d := by unfold cross; ring
  rcases inside with fw | bw
  · have pos := oriented a b c d p q hb hd hq fw
    exact neighbor_minimum a b c d p q hb hd (by omega) fw
  · have pos := oriented c d a b p q hd hb hq bw
    simpa [add_comm] using neighbor_minimum c d a b p q hd hb (by omega) bw

private theorem fib_positive (n : ℕ) : 0<fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h j => exact add_pos h j

theorem fib_fraction_unit (n : ℕ) :
    cross (fib (n+2)) (fib (n+1)) (fib (n+3)) (fib (n+2)) = (-1:ℤ)^n := by
  have h := fib_cassini (n+1)
  simpa only [cross, pow_two (fib (n+2)), pow_succ (-1:ℤ) n, mul_neg_one, neg_neg] using h

private theorem unit_sign (n : ℕ) : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1 := by
  induction n with
  | zero => simp
  | succ n ih => rcases ih with h | h <;> simp [pow_succ,h]

def FibGap (n : ℕ) (p q : ℤ) :=
  Between (fib (n+2)) (fib (n+1)) p q (fib (n+3)) (fib (n+2))

theorem fib_mediant_inside (n : ℕ) : FibGap n (fib (n+4)) (fib (n+3)) := by
  have eq := mediant_children (fib (n+2)) (fib (n+1)) (fib (n+3)) (fib (n+2))
  rw [fib_fraction_unit] at eq
  change cross _ _ (fib (n+4)) (fib (n+3)) = _ ∧ cross (fib (n+4)) (fib (n+3)) _ _ = _ at eq
  rcases unit_sign n with h | h
  · left; exact ⟨by omega, by omega⟩
  · right
    obtain ⟨l,r⟩ := eq
    unfold Inside cross at *
    constructor <;> linarith

theorem fib_fraction_minimum (n : ℕ) (p q : ℤ) (hq : 0<q) (h : FibGap n p q) :
    fib (n+3) ≤ q ∧ (q = fib (n+3) → p = fib (n+4)) :=
  unsigned_minimum _ _ _ _ p q (fib_positive n) (fib_positive (n+1)) hq
    (by rw [fib_fraction_unit]; exact unit_sign n) h

theorem fib_fraction_threshold (n : ℕ) (cap : ℤ) :
    (∃ p q : ℤ, 0<q ∧ q≤cap ∧ FibGap n p q) ↔ fib (n+3) ≤ cap := by
  constructor
  · rintro ⟨p,q,hq,bound,inside⟩
    exact (fib_fraction_minimum n p q hq inside).1.trans bound
  · intro h
    exact ⟨_,_,fib_positive (n+2),h,fib_mediant_inside n⟩


/-- Every interior denominator is a positive combination of the two endpoint denominators. -/
theorem denominator_spectrum (a b c d q : ℤ) (unit : cross a b c d = 1) :
    (∃ p, Inside a b p q c d) ↔ ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ q = b+d+b*i+d*j := by
  constructor
  · rintro ⟨p, gap⟩
    obtain ⟨u,v,hu,hv,_,hq⟩ := (interval_parameterization a b c d p q unit).mp gap
    exact ⟨u-1,v-1,by omega,by omega,by linear_combination hq⟩
  · rintro ⟨i,j,hi,hj,hq⟩
    refine ⟨_, (interval_parameterization a b c d _ q unit).mpr ⟨i+1,j+1,by omega,by omega,rfl,?_⟩⟩
    linear_combination hq

/-- The change of integer coordinates preserves all common divisors, even for negative numerators. -/
theorem coordinate_divisors (a b c d u v k : ℤ) (unit : cross a b c d = 1) :
    (k ∣ a*u+c*v) ∧ (k ∣ b*u+d*v) ↔ (k ∣ u) ∧ (k ∣ v) := by
  have lin (x y s t : ℤ) (hx : k ∣ x) (hy : k ∣ y) : k ∣ s*x+t*y :=
    dvd_add (dvd_mul_of_dvd_right hx s) (dvd_mul_of_dvd_right hy t)
  constructor
  · rintro ⟨hp,hq⟩
    obtain ⟨r,l⟩ := neighbor_inverse a b c d u v unit
    have right : k ∣ cross (a*u+c*v) (b*u+d*v) c d :=
      dvd_sub (dvd_mul_of_dvd_left hq c) (dvd_mul_of_dvd_left hp d)
    have left : k ∣ cross a b (a*u+c*v) (b*u+d*v) :=
      dvd_sub (dvd_mul_of_dvd_right hp b) (dvd_mul_of_dvd_right hq a)
    exact ⟨r ▸ right, l ▸ left⟩
  · rintro ⟨hu,hv⟩
    exact ⟨lin _ _ a c hu hv, lin _ _ b d hu hv⟩

theorem second_denominator (a b c d : ℤ) (hb : 0<b) (hd : 0<d) (unit : cross a b c d = 1) :
    (∃ p, Inside a b p (b+d+min b d) c d) ∧
    ∀ p q, Inside a b p q c d → b+d<q → b+d+min b d≤q := by
  constructor
  · apply (denominator_spectrum a b c d _ unit).mpr
    by_cases order : b≤d
    · exact ⟨1,0,by decide,by decide,by simp [min_eq_left order]⟩
    · exact ⟨0,1,by decide,by decide,by simp [min_eq_right (by omega : d≤b)]⟩
  · intro p q gap strict
    obtain ⟨i,j,hi,hj,eq⟩ := (denominator_spectrum a b c d q unit).mp ⟨p,gap⟩
    by_cases iz : i=0
    · subst i
      simp only [mul_zero,add_zero] at eq
      have pos : 0<j := by
        by_contra! h
        have : j=0 := by omega
        simp [this] at eq
        omega
      have bound := mul_nonneg hd.le (show 0≤j-1 by omega)
      nlinarith [min_le_right b d]
    · have bound := mul_nonneg hb.le (show (0 : ℤ) ≤ i - 1 by omega)
      nlinarith [mul_nonneg hd.le hj, min_le_left b d]


/-- False selects the left subinterval, true the right. The empty path selects the mediant. -/
def weights : List Bool → ℤ × ℤ
  | [] => (1,1)
  | false :: rest => let (u,v) := weights rest; (u+v,v)
  | true :: rest => let (u,v) := weights rest; (u,u+v)

def search : ℕ → ℤ → ℤ → List Bool
  | 0, _, _ => []
  | n+1, u, v =>
    if v < u then false :: search n (u-v) v
    else if u < v then true :: search n u (v-u)
    else []

def walk : List Bool → ℤ → ℤ → ℤ → ℤ → ℤ × ℤ
  | [], a,b,c,d => (a+c,b+d)
  | false :: rest, a,b,c,d => walk rest a b (a+c) (b+d)
  | true :: rest, a,b,c,d => walk rest (a+c) (b+d) c d

def Primitive (p q : ℤ) := ∀ k : ℤ, 0<k → k ∣ p → k ∣ q → k=1

theorem weights_positive (path : List Bool) : 0<(weights path).1 ∧ 0<(weights path).2 := by
  induction path with
  | nil => decide
  | cons side rest ih =>
    cases side <;> simp only [weights] <;> constructor <;> omega

theorem search_weights (path : List Bool) (fuel : ℕ) (bound : path.length ≤ fuel) :
    search fuel (weights path).1 (weights path).2 = path := by
  induction path generalizing fuel with
  | nil => cases fuel <;> simp [search,weights]
  | cons side rest ih =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      have h := weights_positive rest
      have back := ih n (by simpa using bound)
      cases side <;> simp only [weights] <;> simp [search, h.1, h.2, back, not_lt_of_ge (le_add_of_nonneg_right h.2.le)]

theorem weights_injective {x y : List Bool} (eq : weights x = weights y) : x=y := by
  let n := x.length+y.length
  have hx := search_weights x n (by dsimp [n]; omega)
  have hy := search_weights y n (by dsimp [n]; omega)
  rw [eq, hy] at hx
  exact hx.symm

theorem search_reconstruct (fuel : ℕ) (u v : ℤ) (hu : 0<u) (hv : 0<v)
    (red : Primitive u v) (bound : u+v ≤ (fuel:ℤ)+1) : weights (search fuel u v) = (u,v) := by
  induction fuel generalizing u v with
  | zero => omega
  | succ n ih =>
    by_cases left : v<u
    · have reduced : Primitive (u-v) v := by
        intro k hk hdiff hkv
        exact red k hk (by simpa using dvd_add hdiff hkv) hkv
      have back := ih (u-v) v (by omega) hv reduced (by omega)
      simp [search,left,weights,back]
    · by_cases right : u<v
      · have reduced : Primitive u (v-u) := by
          intro k hk hku hdiff
          exact red k hk hku (by simpa using dvd_add hdiff hku)
        have back := ih u (v-u) hu (by omega) reduced (by omega)
        simp [search,left,right,weights,back]
      · have same : u=v := by omega
        subst v
        have one := red u hu (dvd_refl _) (dvd_refl _)
        subst u
        simp [search,weights]

theorem weights_primitive (path : List Bool) : Primitive (weights path).1 (weights path).2 := by
  induction path with
  | nil =>
    intro k hk hk1 _
    exact le_antisymm (Int.le_of_dvd (by decide) hk1) (by omega)
  | cons side rest ih =>
    cases side <;> simp only [weights] <;> intro k hk hl hr
    · exact ih k hk (by simpa using dvd_sub hl hr) hr
    · exact ih k hk hl (by simpa using dvd_sub hr hl)

theorem walk_coordinates (path : List Bool) (a b c d : ℤ) :
    walk path a b c d =
      (a*(weights path).1+c*(weights path).2, b*(weights path).1+d*(weights path).2) := by
  induction path generalizing a b c d with
  | nil => simp [walk,weights]
  | cons side rest ih =>
    cases side <;> simp only [walk,weights,ih,Prod.mk.injEq] <;> constructor <;> ring

def fractionPath (a b p q c d : ℤ) : List Bool :=
  let u := cross p q c d
  let v := cross a b p q
  search (u+v).toNat u v

theorem fraction_search (a b c d p q : ℤ) (unit : cross a b c d=1)
    (inside : Inside a b p q c d) (red : Primitive p q) :
    walk (fractionPath a b p q c d) a b c d = (p,q) := by
  let u := cross p q c d
  let v := cross a b p q
  obtain ⟨hp,hq⟩ := neighbor_coordinates a b c d p q unit
  have prim : Primitive u v := by
    intro k hk hku hkv
    obtain ⟨h1,h2⟩ := (coordinate_divisors a b c d u v k unit).mpr ⟨hku,hkv⟩
    exact red k hk (hp ▸ h1) (hq ▸ h2)
  have hu : 0<u := inside.2
  have hv : 0<v := inside.1
  have back := search_reconstruct (u+v).toNat u v hu hv prim (by omega)
  change walk (search (u+v).toNat u v) a b c d = _
  rw [walk_coordinates,back]
  exact Prod.ext hp.symm hq.symm

theorem walk_injective (a b c d : ℤ) (unit : cross a b c d=1) {x y : List Bool}
    (eq : walk x a b c d = walk y a b c d) : x=y := by
  rw [walk_coordinates, walk_coordinates] at eq
  obtain ⟨ep,eq'⟩ := Prod.mk.inj eq
  have xinv := neighbor_inverse a b c d (weights x).1 (weights x).2 unit
  rw [ep,eq'] at xinv
  have yinv := neighbor_inverse a b c d (weights y).1 (weights y).2 unit
  exact weights_injective (Prod.ext (xinv.1.symm.trans yinv.1) (xinv.2.symm.trans yinv.2))

theorem walk_range (a b c d p q : ℤ) (unit : cross a b c d=1) :
    (∃ path, walk path a b c d = (p,q)) ↔ Inside a b p q c d ∧ Primitive p q := by
  constructor
  · rintro ⟨path,eq⟩
    rw [walk_coordinates] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have pos := weights_positive path
    refine ⟨(interval_parameterization a b c d _ _ unit).mpr ⟨_,_,pos.1,pos.2,rfl,rfl⟩,?_⟩
    intro k hk hp hq
    obtain ⟨hu,hv⟩ := (coordinate_divisors a b c d _ _ k unit).mp ⟨hp,hq⟩
    exact weights_primitive path k hk hu hv
  · rintro ⟨inside,red⟩
    exact ⟨_,fraction_search a b c d p q unit inside red⟩


def zigzag : ℕ → Bool → List Bool
  | 0, _ => []
  | n+1, side => side :: zigzag n (!side)

theorem zigzag_weights (n : ℕ) :
    weights (zigzag n true) = (fib (n+1), fib (n+2)) ∧
    weights (zigzag n false) = (fib (n+2), fib (n+1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [zigzag, Bool.not_true, Bool.not_false, weights, ih.1, ih.2]
    let x := fib (n+1)
    let y := fib (n+2)
    change (y,y+x)=(y,x+y) ∧ (x+y,y)=(x+y,y)
    rw [add_comm y x]
    exact ⟨rfl,rfl⟩

theorem zigzag_fractions (n : ℕ) : walk (zigzag n true) 1 1 2 1 = (fib (n+4),fib (n+3)) := by
  rw [walk_coordinates, (zigzag_weights n).1]
  change (1*fib (n+1)+2*fib (n+2),1*fib (n+1)+1*fib (n+2)) =
    (fib (n+2)+(fib (n+1)+fib (n+2)),fib (n+1)+fib (n+2))
  congr 1 <;> ring


theorem zigzag_length (n : ℕ) (side : Bool) : (zigzag n side).length=n := by
  induction n generalizing side with
  | zero => rfl
  | succ n ih => simp [zigzag,ih]

theorem weights_envelope (path : List Bool) :
    (weights path).1 ≤ fib (path.length+2) ∧ (weights path).2 ≤ fib (path.length+2) ∧
    (weights path).1 + (weights path).2 ≤ fib (path.length+3) := by
  induction path with
  | nil => decide
  | cons side rest ih =>
    have pos := weights_positive rest
    let u := (weights rest).1
    let v := (weights rest).2
    let x := fib (rest.length+2)
    let y := fib (rest.length+3)
    change u≤x ∧ v≤x ∧ u+v≤y at ih
    cases side
    · change u+v≤y ∧ v≤y ∧ u+v+v≤x+y
      dsimp only [u,v] at *
      omega
    · change u≤y ∧ u+v≤y ∧ u+(u+v)≤x+y
      dsimp only [u,v] at *
      omega

def peak (n : ℕ) (b d : ℤ) := min b d * fib (n+1) + max b d * fib (n+2)

theorem walk_denominator_bound (path : List Bool) (a b c d : ℤ) (hb : 0≤b) (hd : 0≤d) :
    (walk path a b c d).2 ≤ peak path.length b d := by
  rw [walk_coordinates]
  obtain ⟨u,v,s⟩ := weights_envelope path
  change _ ≤ fib (path.length+1)+fib (path.length+2) at s
  by_cases order : b≤d
  · simp only [peak,min_eq_left order,max_eq_right order]
    nlinarith [mul_le_mul_of_nonneg_left s hb,
      mul_le_mul_of_nonneg_left v (show 0≤d-b by omega)]
  · have rev : d≤b := by omega
    simp only [peak,min_eq_right rev,max_eq_left rev]
    nlinarith [mul_le_mul_of_nonneg_left s hd,
      mul_le_mul_of_nonneg_left u (show 0≤b-d by omega)]

theorem walk_denominator_maximum (n : ℕ) (a b c d : ℤ) (hb : 0≤b) (hd : 0≤d) :
    (∃ path, path.length=n ∧ (walk path a b c d).2=peak n b d) ∧
    ∀ path : List Bool, path.length=n → (walk path a b c d).2≤peak n b d := by
  constructor
  · by_cases order : b≤d
    · exact ⟨zigzag n true,zigzag_length _ _,
        by rw [walk_coordinates,(zigzag_weights n).1]; simp [peak,order]⟩
    · have rev : d≤b := by omega
      exact ⟨zigzag n false,zigzag_length _ _,
        by rw [walk_coordinates,(zigzag_weights n).2]; simp [peak,min_eq_right rev,max_eq_left rev,add_comm]⟩
  · intro path len
    simpa only [len] using walk_denominator_bound path a b c d hb hd


/-- A norm-one pair supplies rational endpoints d*y/x and x/y around sqrt d. -/
theorem pell_bracket_errors (d x y : ℤ) (unit : x^2-d*y^2=1) :
    cross (d*y) x x y=1 ∧ (d*y)^2-d*x^2= -d := by
  constructor
  · unfold cross; linear_combination unit
  · linear_combination -d*unit

theorem pell_bracket_norm (d x y u v : ℤ) (unit : x^2-d*y^2=1) :
    (d*y*u+x*v)^2-d*(x*u+y*v)^2=v^2-d*u^2 := by
  linear_combination (v^2-d*u^2)*unit

theorem pell_bracket_parameterization (d x y p q r : ℤ) (unit : x^2-d*y^2=1) :
    Inside (d*y) x p q x y ∧ p^2-d*q^2=r ↔
      ∃ u v : ℤ, 0<u ∧ 0<v ∧ p=d*y*u+x*v ∧ q=x*u+y*v ∧ v^2-d*u^2=r := by
  have coords := interval_parameterization (d*y) x x y p q (pell_bracket_errors d x y unit).1
  constructor
  · rintro ⟨gap,hr⟩
    obtain ⟨u,v,hu,hv,rfl,rfl⟩ := coords.mp gap
    exact ⟨u,v,hu,hv,rfl,rfl,(pell_bracket_norm d x y u v unit).symm.trans hr⟩
  · rintro ⟨u,v,hu,hv,hp,hq,hr⟩
    exact ⟨coords.mpr ⟨u,v,hu,hv,hp,hq⟩,by rw [hp,hq,pell_bracket_norm d x y u v unit,hr]⟩

theorem pell_bracket_minimum (d x y : ℤ) (hx : 0<x) (hy : 0<y) (unit : x^2-d*y^2=1) :
    Inside (d*y) x (d*y+x) (x+y) x y ∧
    ∀ p q, Inside (d*y) x p q x y → x+y≤q ∧ (q=x+y → p=d*y+x) := by
  have det := (pell_bracket_errors d x y unit).1
  obtain ⟨l,r⟩ := mediant_children (d*y) x x y
  exact ⟨⟨by rw [l,det]; decide,by rw [r,det]; decide⟩,fun p q => neighbor_minimum _ _ _ _ p q hx hy det⟩

theorem pell_bracket_spectrum (d x y q : ℤ) (unit : x^2-d*y^2=1) :
    (∃ p, Inside (d*y) x p q x y) ↔ ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ q=x+y+x*i+y*j :=
  denominator_spectrum _ _ _ _ q (pell_bracket_errors d x y unit).1

/-- Squaring the Pell unit gives a new unit whose two endpoints are strictly interior. -/
theorem pell_bracket_refine (d x y : ℤ) (hd : 0<d) (hx : 0<x) (hy : 0<y) (unit : x^2-d*y^2=1) :
    let X := x^2+d*y^2
    let Y := 2*x*y
    X^2-d*Y^2=1 ∧ Inside (d*y) x (d*Y) X x y ∧ Inside (d*y) x X Y x y := by
  dsimp only
  have det := (pell_bracket_errors d x y unit).1
  refine ⟨?_,(interval_parameterization _ _ _ _ _ _ det).mpr ⟨x,d*y,hx,mul_pos hd hy,?_,?_⟩,
    (interval_parameterization _ _ _ _ _ _ det).mpr ⟨y,x,hy,hx,?_,?_⟩⟩
  · calc
      _ = (x^2-d*y^2)^2 := by ring
      _ = 1 := by rw [unit]; decide
  all_goals ring

/-- Gap multiplier for the recurrence u(n+2)=p*u(n+1)+q*u(n). -/
def fundamental (p q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => p*fundamental p q (n+1)+q*fundamental p q n

theorem general_gap (hu : Follows p q u) (hv : Follows p q v) (n r : ℕ) :
    u n*v (n+r)-u (n+r)*v n=fundamental p q r*det u v n := by
  induction r using Nat.twoStepInduction with
  | zero => simp [fundamental]
  | one => simp [fundamental,det]
  | more r ha hb =>
    simp only [← Nat.add_assoc] at hb
    rw [← Nat.add_assoc,hu (n+r),hv (n+r),fundamental]
    linear_combination q*ha + p*hb

theorem shifted_minor (hu : Follows p q u) (hv : Follows p q v) (n i j : ℕ) :
    u (i+n)*v (n+j)-u (i+n+j)*v n =
      (-q)^n*fundamental p q j*(u i*v 1-u (i+1)*v 0) := by
  have shift : Follows p q (fun k => u (i+k)) := fun k => by
    simpa only [← Nat.add_assoc] using hu (i+k)
  have h := general_gap shift hv n j
  rw [det_initial shift hv] at h
  simp only [← Nat.add_assoc,Nat.add_zero] at h
  linear_combination h

theorem recurrence_vajda (hu : Follows p q u) (n i j : ℕ) :
    u (n+i)*u (n+j)-u n*u (n+i+j)=
      (-q)^n*fundamental p q i*fundamental p q j*(u 1^2-u 0*u 2) := by
  have shift : Follows p q (fun k => u (k+1)) := fun k => hu (k+1)
  have base := general_gap hu shift 0 i
  simp only [det,Nat.zero_add] at base
  have h := shifted_minor hu hu n i j
  rw [Nat.add_comm i n] at h
  linear_combination h - (-q)^n*fundamental p q j*base

theorem recurrence_catalan (hu : Follows p q u) (n r : ℕ) :
    u (n+r)^2-u n*u (n+2*r)=(-q)^n*fundamental p q r^2*(u 1^2-u 0*u 2) := by
  rw [show n+2*r=n+r+r by omega]
  linear_combination recurrence_vajda hu n r r
end RecurrenceDeterminants
