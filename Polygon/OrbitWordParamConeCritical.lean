import Polygon.OrbitWordParamConeDirectRapid
import Polygon.OrbitWordParamConeStableGap

/-! # Uniform elimination of the complete geometric image part -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

open CornerRate.Sector
namespace Slab
variable {W : Slab} {L : ℝ}

structure Clear (W : Slab) (S : Finset ℤ) (L : ℝ) (x : Rays) : Prop where
  prior : L < W.lo
  positive : 0 < x.1.1
  visible_gap : ∀ j, visible x j → j ∈ S ∧ distanceAt x j ≤ L

def reflected (W : Slab) (x : Rays) (h p T : ℝ) :=
  (W.test h p T).action (primary x.1.1 x.1.2 x.2.1 x.2.2)

theorem reflected_rapid (S : Finset ℤ) (hL : L < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Rays, W.Clear S L x → ∀ h p T : ℝ,
      |p/h|^j * ‖W.reflected x h p T‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := W.direct_rapid hL j
  refine ⟨S.card*C,by positivity,fun x hx u p T => ?_⟩
  let U := CornerRate.Angle.Geometric.sheets (π/x.1.1) (π*x.1.2/x.1.1)
  let D := fun i => imageDistance x.2.1 x.2.2 (imageAngle x.1.1 x.1.2 i)
  let F := fun i => (W.test u p T).action (CornerRate.Angle.Sommerfeld.geometricWave (D i))
  classical
  let V := U.filter (visible x)
  have hV : V ⊆ S := fun i hi => (hx.visible_gap i (Finset.mem_filter.mp hi).2).1
  have he : W.reflected x u p T = ∑ i ∈ V, F i := by
    rw [reflected,Test.action_primary]
    unfold V
    rw [Finset.sum_filter]
    simp only [visible,angleAt,imageAngle_eq hx.positive,U,F,D]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ |p/u|^j)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ C ?_).trans ?_
  · intro i hi
    have hd : D i ≤ L := by
      unfold D
      rw [imageAngle_eq hx.positive]
      exact (hx.visible_gap i (Finset.mem_filter.mp hi).2).2
    exact h (D i) ⟨sqrt_nonneg _,hd⟩ u p T
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hV) hC

def lagged (W : Slab) (x : Rays) (h p T : ℝ) :=
  (W.test h p T).action (retarded x.1.1 x.1.2 x.2.1 x.2.2)

theorem compare (S : Finset ℤ) (hL : L < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Rays, W.Clear S L x →
      0 < x.2.1 → 0 < x.2.2 → ∀ (H : W.Captures (x.2.1+x.2.2)) (h p T : ℝ),
      |p/h|^j * ‖W.lagged x h p T -
        phase (p/h*(x.2.1+x.2.2-T)) * ((√(x.2.1*x.2.2))⁻¹ •
          H.gate.moving x.1 x.2.1 x.2.2 h p)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := reflected_rapid S hL j
  refine ⟨C,hC,fun x hx hr hs H u p T => ?_⟩
  have he : W.lagged x u p T = W.reflected x u p T +
      W.lag x.1.1 x.1.2 x.2.1 x.2.2 u p T :=
    (W.test u p T).action_retarded hx.positive hr hs _
  rw [he,H.lag_eq,add_sub_cancel_right]
  exact h x hx _ _ _

end Slab

end Polygon.Transfer.NormalForm.Cone
