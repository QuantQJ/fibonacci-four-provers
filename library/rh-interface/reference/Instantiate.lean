import FleetHeatPositivityRH
namespace RHInterface
-- These are parameterized interfaces. Analytic detection and positivity remain explicit inputs.
def heat_positive (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ b, 0 < b → b ≤ 1 → ∀ a, 0 ≤ T b a

def critical_line {Z : Type*} (zero : Z → Prop) (re : Z → ℝ) : Prop :=
  ∀ z, zero z → re z = 1/2

theorem ordinate_reduction {Z : Type*} (zero : Z → Prop) (re im : Z → ℝ)
    (hcoord : ∀ z, im z = 1/2-re z)
    (hreal : ∀ z, zero z → im z = 0) : critical_line zero re := by
  intro z hz
  have := hcoord z
  have := hreal z hz
  linarith

theorem heat_criterion {Z I : Type*} (zero : Z → Prop) (re im : Z → ℝ)
    (at_index : I → Z) (T : ℝ → ℝ → ℝ)
    (hcoord : ∀ z, im z = 1/2-re z)
    (enumerates : ∀ z, zero z → ∃ i, at_index i = z)
    (detect : heat_positive T → ∀ i, im (at_index i) = 0)
    (forward : critical_line zero re → heat_positive T) :
    critical_line zero re ↔ heat_positive T := by
  constructor
  · exact forward
  · intro hp
    apply ordinate_reduction zero re im hcoord
    intro z hz
    obtain ⟨i, hi⟩ := enumerates z hz
    simpa only [hi] using detect hp i

theorem arithmetic_transfer (RH : Prop) (T A : ℝ → ℝ → ℝ)
    (eq : ∀ b, 0 < b → b ≤ 1 → ∀ a, T b a = A b a)
    (criterion : RH ↔ heat_positive T) : RH ↔ heat_positive A := by
  rw [criterion]
  constructor
  · intro h b hb hb1 a
    rw [← eq b hb hb1 a]
    exact h b hb hb1 a
  · intro h b hb hb1 a
    rw [eq b hb hb1 a]
    exact h b hb hb1 a

theorem dominant_contradiction (m E q : ℝ)
    (hm : 1 ≤ m) (hE : 0 < E) (hq : q < 1) (hbound : m*E ≤ q*E) : False := by
  nlinarith

theorem shifted_height (beta gamma alpha delta : ℝ) :
    beta^2-(gamma-(alpha+delta))^2 =
    beta^2-(gamma-alpha)^2+2*delta*(gamma-alpha)-delta^2 := by ring
end RHInterface

open Complex Reduction OffLineDetection ZeroSumLimit GaussianTest
namespace RHInterfaceReference
theorem heat_equivalence : RiemannHypothesis ↔
    ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ a : ℝ,
      0 ≤ (∑' x : Index, gaussHat b a (t x)).re := by
  rw [Reduction.riemannHypothesis_iff]
  exact RHInterface.heat_criterion IsNontrivialZero Complex.re
    (fun z => (ordinate z).im) canonical
    (fun b a => (∑' x : Index, gaussHat b a (t x)).re)
    ordinate_im
    (fun z hz => multEnum_canonical.exists_index hz)
    (fun hp i => FleetHeatPositivityRH.ordinates_real_of_heat_positivity hp i)
    (fun hc b hb _ a => FleetHeatPositivityRH.heat_positivity_of_RH
      (Reduction.riemannHypothesis_iff.mpr hc) hb a)

theorem arithmetic_equivalence : RiemannHypothesis ↔
    ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ a : ℝ,
      0 ≤ (FleetFullLineArithmetic.rhs (gauss b a)).re := by
  exact RHInterface.arithmetic_transfer RiemannHypothesis
    (fun b a => (∑' x : Index, gaussHat b a (t x)).re)
    (fun b a => (FleetFullLineArithmetic.rhs (gauss b a)).re)
    (fun b hb _ a => congrArg Complex.re (FleetPrimePoleBoundRH.zero_trace_eq_rhs hb a))
    heat_equivalence
end RHInterfaceReference
#print axioms RHInterfaceReference.heat_equivalence
#print axioms RHInterfaceReference.arithmetic_equivalence
