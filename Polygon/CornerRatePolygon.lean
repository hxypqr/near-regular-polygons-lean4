import Polygon.CornerRateBridge
import Polygon.CornerRateFaces

/-! A side-by-side sufficient condition for the real-axis heat
estimate. The quadratic mixed-area formula is only needed under the
ordinary no-collapse condition. -/

noncomputable section
namespace Polygon.CornerRate
open MeasureTheory Filter Topology Set Metric Real Erosion ShapeRate

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {a C : ℝ}
  {P : ℝ → Body} {L : Law Ω}

/-- All coordinates and supports use the original unscaled bridge.
The face-contact condition uses coordinates centered at any enclosing
disk. The support mean is the one-dimensional bridge maximum mean. -/
structure Sides (L : Law Ω) (P : ℝ → Body) (n : ℕ) (a C : ℝ) where
  side : ℝ → Fin n → ℝ
  left : ℝ → Fin n → ℝ
  right : ℝ → Fin n → ℝ
  height : ℝ → Fin n → Ω → ℝ
  width : ℝ → Ω → Fin n → ℝ
  outer : ℝ → Ω → ℝ
  nonneg : 0 ≤ C
  area_le : ∀ s ∈ Icc (0:ℝ) 1, area (P s) ≤ C
  perimeter_le : ∀ s ∈ Icc (0:ℝ) 1, perimeter (P s) ≤ C
  perimeter_eq : ∀ s ∈ Icc (0:ℝ) 1, perimeter (P s) = ∑ i, side s i
  side_pos : ∀ s ∈ Icc (0:ℝ) 1, ∀ i, 0 < side s i
  cutoff : ∀ s ∈ Icc (0:ℝ) 1, ∀ i,
    a*(factor (left s i) + factor (right s i)) ≤ 2*side s i
  height_int : ∀ s ∈ Icc (0:ℝ) 1, ∀ i, Integrable (height s i) L.μ
  height_mean : ∀ s ∈ Icc (0:ℝ) 1, ∀ i, (∫ ω, height s i ω ∂L.μ) = sqrt (π/8)
  outer_int : ∀ s ∈ Icc (0:ℝ) 1, Integrable (outer s) L.μ
  bounds : ∀ s ∈ Icc (0:ℝ) 1, ∀ᵐ ω ∂L.μ, ∀ R : ℝ, 0 ≤ R →
    L.path ω ⊆ closedBall 0 R → (∀ i, ‖height s i ω‖ ≤ R) ∧ ‖outer s ω‖ ≤ C * R^2
  contacts : ∀ s ∈ Icc (0:ℝ) 1, ∀ᵐ ω ∂L.μ, ∀ c R, 0 ≤ R →
    L.path ω ⊆ closedBall c R → ∀ i,
    width s ω i = 0 ∨ Face R (left s i) (right s i) (width s ω i)
  mixed : ∀ s ∈ Icc (0:ℝ) 1, ∀ b : ℝ, 0 < b → ∀ᵐ ω ∂L.μ,
    (∀ i, b * width s ω i < side s i) →
    sample (P s) b L.path ω = area (P s) -
      b*(∑ i, side s i * height s i ω) + b^2*outer s ω

namespace Sides

variable (D : Sides L P n a C)

def model : Model L P a C where
  length s ω := ∑ i, D.side s i * D.height s i ω
  outer := D.outer
  nonneg := D.nonneg
  area_le := D.area_le
  length_int s hs := integrable_finsetSum _
    (fun i _ => (D.height_int s hs i).const_mul (D.side s i))
  outer_int := D.outer_int
  mean s hs := by
    rw [integral_finsetSum _ (fun i _ => (D.height_int s hs i).const_mul (D.side s i)),
      D.perimeter_eq s hs,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [integral_const_mul,D.height_mean s hs i,mul_comm]
  bounds s hs := by
    filter_upwards [D.bounds s hs] with ω hω R hR hsub
    obtain ⟨h₁,h₂⟩ := hω R hR hsub
    refine ⟨?_,h₂⟩
    calc
      _ ≤ ∑ i, ‖D.side s i * D.height s i ω‖ := norm_sum_le _ _
      _ ≤ ∑ i, D.side s i * R := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [norm_mul,Real.norm_of_nonneg (D.side_pos s hs i).le]
        exact mul_le_mul_of_nonneg_left (h₁ i) (D.side_pos s hs i).le
      _ ≤ _ := by
        rw [← Finset.sum_mul,← D.perimeter_eq s hs]
        exact mul_le_mul_of_nonneg_right (D.perimeter_le s hs) hR
  quadratic s hs t ht := by
    filter_upwards [D.contacts s hs,D.mixed s hs _ (by positivity : 0 < sqrt (2*t))]
      with ω hc hm hfit
    refine exact_of_contacts (D.side s) (D.left s) (D.right s) (D.width s ω)
      (D.side_pos s hs) (D.cutoff s hs) hc ?_ hfit
    intro h
    simpa only [sq_sqrt (by positivity : 0 ≤ 2*t)] using hm h

/-- The unit-side regular polygons all admit the same convenient
lower cutoff 11/20 with its square strictly above 0.30. -/
theorem regular_arc (B : Motion L) (ha : 11/20 ≤ a)
    (hd : ∀ m : ℕ, ∃ (p : ℕ) (D' : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ContDiffOn ℝ ((m:WithTop ℕ∞)+1) (D.model.residual t) (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (m+1) (D.model.residual t) (Icc 0 1) s‖
        ≤ D'*(t⁻¹)^p) :
    ∃ d : ℝ, 0.30 < d ∧ Arc D.model.residual d :=
  D.model.bridge_arc B (by linarith) (by nlinarith) hd

end Sides
end Polygon.CornerRate
