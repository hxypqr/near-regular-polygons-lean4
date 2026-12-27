import Polygon.CapacityRestrictedRatios

/-! Actual scalar representatives on the open outer domains.
No values of a moving quotient on a boundary are specified. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Metric MeasureTheory Set
open scoped Topology NNReal

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

structure InteriorModes (F : Family A R P K) where
  u : ℕ → ℕ → Plane → ℝ
  v : ℕ → Plane → ℝ
  bound : ℕ → ℕ → ℝ≥0
  uniform : ∀ j, ∃ C, ∀ᶠ i in atTop, bound i j ≤ C
  represents : ∀ i j, ∀ᵐ p ∂volume, p ∈ interior (F.outer i).pts →
    inclusion A ((F.spaces.pair i).outerMode j) p = u i j p
  nonzero : ∀ i, ∀ p ∈ interior (F.outer i).pts, u i 0 p ≠ 0
  smooth : ∀ i j, ∀ p ∈ interior (F.outer i).pts, DifferentiableAt ℝ (u i j) p
  gradient : ∀ i j, ∀ p ∈ interior (F.outer i).pts,
    ‖fderiv ℝ (fun x => u i j x / u i 0 x) p‖₊ ≤ bound i j
  limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0
  converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun i => u i j p) atTop (𝓝 (v j p))

lemma outer_vanish (F : Family A R P K) (i j : ℕ) :
    ∀ᵐ p ∂volume, p ∉ interior (F.outer i).pts →
      inclusion A ((F.spaces.pair i).outerMode j) p = 0 := by
  let W := F.spaces.pair i
  have hw : W.outerMode j ∈ W.Q := W.Q.smul_mem _ (W.q_mem _)
  have hh : (inclusion A (W.outerMode j),(W.outerMode j).val) ∈ Strict.H0 (F.outer i) := hw
  exact Strict.vanish hh

namespace InteriorModes
variable (M : InteriorModes F)

def ratio (i j : ℕ) (x : Plane) : ℝ := M.u i j x / M.u i 0 x

lemma lip (i j : ℕ) :
    LipschitzOnWith (M.bound i j) (M.ratio i j) (interior (F.outer i).pts) := by
  refine (F.outer i).convex.interior.lipschitzOnWith_of_nnnorm_fderiv_le ?_ (M.gradient i j)
  intro p hp
  change DifferentiableAt ℝ (fun x => M.u i j x / M.u i 0 x) p
  simp only [div_eq_mul_inv]
  exact (M.smooth i j p hp).mul
    ((M.smooth i 0 p hp).inv (M.nonzero i p hp))

lemma pointwise (j : ℕ) (p : Plane) (hp : p ∈ interior R.pts) :
    Tendsto (fun i => M.ratio i j p) atTop (𝓝 (M.v j p / M.v 0 p)) :=
  (M.converges j p hp).div (M.converges 0 p hp) (M.limit_nonzero p hp)

variable [CompactSpace A.pts]

lemma mode (D : Factory A) (i j : ℕ) :
    ∀ᵐ p ∂volume, inclusion A ((F.spaces.pair i).outerMode j) p =
      M.ratio i j (D.e p) * inclusion A ((F.spaces.pair i).outerMode 0) p := by
  filter_upwards [M.represents i j,M.represents i 0,outer_vanish F i j,outer_vanish F i 0]
    with p hp hq h₁ h₂
  by_cases h : p ∈ interior (F.outer i).pts
  · have ha := (F.q i).inside (interior_subset h)
    rw [hp h,hq h,show D.e p = ⟨p,ha⟩ from D.fixed ⟨p,ha⟩]
    exact (div_mul_cancel₀ _ (M.nonzero i p h)).symm
  rw [h₁ h,h₂ h,mul_zero]

end InteriorModes
end Polygon.Capacity.Dirichlet
