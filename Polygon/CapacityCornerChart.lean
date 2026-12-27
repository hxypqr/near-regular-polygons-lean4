import Polygon.CapacityRatioPartials
import Polygon.CapacityPathComponents

/-! At a point in a vertex patch, two one-variable restrictions of
the modes suffice for the full Cartesian quotient estimate. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Real Filter Expansion
open scoped Topology

variable {C R c : ℝ} {p : Plane} {u w : Plane → ℝ}

def CornerChart (u w : Plane → ℝ) (p : Plane) (R C c : ℝ) : Prop :=
  ∃ (S T : Expansion) (r θ : ℝ) (v : Plane) (x y : ℝ → Plane),
    (∀ j, |S.coeff j| ≤ C) ∧ (∀ j, |T.coeff j| ≤ C) ∧
    c ≤ T.coeff 1 ∧ 0 < r ∧ r < R/2 ∧ modulus R C * r ≤ c/2 ∧ S.ν = T.ν ∧
    0 < θ ∧ θ < π/T.ν ∧ x r = p ∧ y θ = p ∧ ‖v‖ = 1 ∧
    HasDerivAt x v r ∧ HasDerivAt y (r • Side.turn v) θ ∧
    (∀ᶠ t in 𝓝 r, u (x t) = S.wave R t θ ∧ w (x t) = T.wave R t θ) ∧
    (∀ᶠ t in 𝓝 θ, u (y t) = S.wave R r t ∧ w (y t) = T.wave R r t)

theorem CornerChart.bound (H : CornerChart u w p R C c)
    (hR : 0 < R) (hc : 0 < c)
    (hf : DifferentiableAt ℝ (fun q => u q / w q) p) :
    ‖fderiv ℝ (fun q => u q / w q) p‖ ≤ 8*(C+c/2)*modulus R C/c^2 := by
  obtain ⟨S,T,r,θ,v,x,y,hS,hT,ht,hr,hs,hm,hν,hθ,hθ',hp,hq,hv,hx,hy,h₁,h₂⟩ := H
  obtain ⟨hd,ha⟩ := ratio_partials hS hT hR hc ht hr hs hm hν hθ hθ'
  refine le_trans (le_of_eq (Side.path_components (w := S.ratioGrad T R r θ)
    hp hq hr hv hx hy hf ?_ ?_)) (S.ratio_bound T hS hT hR hc ht hr hs hm θ).2
  · apply hd.congr_of_eventuallyEq
    filter_upwards [h₁] with t hh
    exact congrArg₂ (· / ·) hh.1 hh.2
  apply ha.congr_of_eventuallyEq
  filter_upwards [h₂] with t hh
  exact congrArg₂ (· / ·) hh.1 hh.2

end Polygon.Capacity.Dirichlet
