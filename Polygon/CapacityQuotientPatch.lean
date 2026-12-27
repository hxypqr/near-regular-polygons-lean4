import Polygon.CapacityCornerChart
import Polygon.CapacityInteriorModes

/-! Interior mode data can be constructed by local side estimates
together with actual radial and angular restrictions at corners. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Expansion
open scoped Topology NNReal

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

def QuotientPatch (u w : Plane → ℝ) (p : Plane) (L : ℝ≥0) : Prop :=
  (∃ s ∈ 𝓝 p, LipschitzOnWith L (fun q => u q / w q) s) ∨
  (∃ ρ C c : ℝ, 0 < ρ ∧ 0 < c ∧ 8*(C+c/2)*modulus ρ C/c^2 ≤ L ∧
    CornerChart u w p ρ C c)

lemma QuotientPatch.estimate {u w : Plane → ℝ} {p : Plane} {L : ℝ≥0}
    (h : QuotientPatch u w p L) (hu : DifferentiableAt ℝ u p)
    (hw : DifferentiableAt ℝ w p) (h₀ : w p ≠ 0) :
    ‖fderiv ℝ (fun q => u q / w q) p‖₊ ≤ L := by
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ (fun q => u q / w q) p‖ ≤ (L:ℝ)
  rcases h with ⟨s,hs,hl⟩ | ⟨ρ,C,c,hρ,hc,hL,hchart⟩
  · exact norm_fderiv_le_of_lipschitzOn ℝ hs hl
  refine (hchart.bound hρ hc ?_).trans hL
  simp only [div_eq_mul_inv]
  exact hu.mul (hw.inv h₀)

def InteriorModes.of_patches (F : Family A R P K)
    (u : ℕ → ℕ → Plane → ℝ) (v : ℕ → Plane → ℝ) (bound : ℕ → ℕ → ℝ≥0)
    (uniform : ∀ j, ∃ C, ∀ᶠ i in atTop, bound i j ≤ C)
    (represents : ∀ i j, ∀ᵐ p ∂volume, p ∈ interior (F.outer i).pts →
      inclusion A ((F.spaces.pair i).outerMode j) p = u i j p)
    (nonzero : ∀ i, ∀ p ∈ interior (F.outer i).pts, u i 0 p ≠ 0)
    (smooth : ∀ i j, ∀ p ∈ interior (F.outer i).pts, DifferentiableAt ℝ (u i j) p)
    (patch : ∀ i j, ∀ p ∈ interior (F.outer i).pts, QuotientPatch (u i j) (u i 0) p (bound i j))
    (limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0)
    (converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun i => u i j p) atTop (𝓝 (v j p))) :
    InteriorModes F where
  u := u
  v := v
  bound := bound
  uniform := uniform
  represents := represents
  nonzero := nonzero
  smooth := smooth
  gradient := fun i j p hp => (patch i j p hp).estimate (smooth i j p hp)
    (smooth i 0 p hp) (nonzero i p hp)
  limit_nonzero := limit_nonzero
  converges := converges

end Polygon.Capacity.Dirichlet
