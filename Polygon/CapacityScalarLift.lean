import Polygon.CapacityLiftTest
import Polygon.CapacityLipRealization
import Polygon.CapacityScalarColumns

/-! A scalar Lipschitz lifting gives an actual Dirichlet extension.
The derivative identity is recovered from local pointwise values. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side OrbitMark
open scoped Topology NNReal

attribute [local instance] separable

variable {A R : Body} [CompactSpace A.pts] {P K : ℕ → Body} {n : ℕ}

def ScalarLift (S : Family A R P K) (u : ℕ → C(A.pts,ℝ)) (f : ℕ → ℝ → ℝ)
    (c v : ℕ → Plane) (a b h : ℝ) : Prop :=
  ∃ r d L : ℝ, 0 < r ∧ r < edge ∧ 0 < d ∧ d ≤ L ∧ ∀ᶠ i in atTop,
    let I := aligned (K i) R
    ∃ (U : ℝ → ℝ → ℝ) (η : Plane → ℝ) (l : Plane → ℝ) (z : ℝ → ℝ) (C D : ℝ≥0),
      Reflected U r d L ∧ Trials.Smooth η ∧
      (∀ p ∈ A.pts, η p = (u i ((model A).e p))^2) ∧
      (∀ p ∈ I.pts, |η p| ≤ L ∧ ‖Strict.grad η p‖ ≤ L) ∧
      (∀ p ∈ interior (S.outer i).pts, p ∉ I.pts → p ∉ cut (c i) (v i) I a b h →
        u i ((model A).e p) = 0) ∧
      (∀ᵐ p ∂volume, p ∉ I.pts → l p =
        (u i ((model A).e p))^2 * inclusion A ((S.spaces.pair i).outerMode 0) p) ∧
      LipschitzWith C l ∧ (∀ p ∉ A.pts, l p = 0) ∧
      (∀ y, frame (c i) (v i) y ∈ interior I.pts →
        frame (c i) (v i) y ∈ tsupport η → y ∈ box r d) ∧
      LipschitzWith D z ∧ EqOn z (Side.trace U (f i)) (Metric.ball edge r) ∧
      ∀ p ∈ interior I.pts, l p = η p * z (axialCoord (c i) (v i) p)

theorem ScalarLift.lift {S : Family A R P K} {u : ℕ → C(A.pts,ℝ)} {f : ℕ → ℝ → ℝ}
    {c v : ℕ → Plane} {a b h : ℝ} (H : ScalarLift S u f c v a b h)
    (hv : ∀ᶠ i in atTop, ‖v i‖ = 1) : Lift S u f c v a b h := by
  obtain ⟨r,d,L,hr,hre,hd,hL,hl⟩ := H
  refine ⟨r,d,L,hr,hre,hd,hL,?_⟩
  filter_upwards [hl,hv] with i hi hvi
  obtain ⟨U,η,l,z,C,D,hU,hη,he,hg,hs,hext,hC,hout,hcut,hz,ht,hint⟩ := hi
  obtain ⟨w,hw⟩ := realize_lip hC hout
  refine ⟨U,η,w,hU,hη,he,(fun p hp => (hg p hp).2),hs,?_,
    scalar_columns (mask _) hvi (hd.le.trans hL) hC hw hη hg hcut hz ht hint⟩
  filter_upwards [hw,hext] with p hp hx
  rw [hp]
  exact hx

end Polygon.Capacity.Dirichlet
