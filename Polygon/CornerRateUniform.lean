import Polygon.CornerRateCut

/-! Normalized Lebesgue measure on the cut circle. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric Angles

def uniformAngle : Measure ℝ :=
  (ENNReal.ofReal (2*π))⁻¹ • volume.restrict (Ico 0 (2*π))

lemma uniformAngle_apply (E : Set ℝ) :
    uniformAngle E = (ENNReal.ofReal (2*π))⁻¹ * volume (E ∩ Ico 0 (2*π)) := by
  rw [uniformAngle,Measure.smul_apply,Measure.restrict_apply' measurableSet_Ico]
  rfl

instance : IsProbabilityMeasure uniformAngle where
  measure_univ := by
    rw [uniformAngle_apply,univ_inter,Real.volume_Ico,sub_zero,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

lemma uniformAngle_real (E : Set ℝ) :
    uniformAngle.real E = volume.real (E ∩ Ico 0 (2*π)) / (2*π) := by
  rw [Measure.real,uniformAngle_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity),Measure.real,div_eq_mul_inv,mul_comm]

lemma uniformAngle_ae : ∀ᵐ x ∂uniformAngle, x ∈ Ico 0 (2*π) := by
  rw [ae_iff,uniformAngle_apply]
  change (ENNReal.ofReal (2*π))⁻¹ * volume ((Ico 0 (2*π))ᶜ ∩ Ico 0 (2*π)) = 0
  rw [compl_inter_self,measure_empty,mul_zero]

lemma uniformAngle_avoid {E : Set ℝ} (he : E.Countable) :
    ∀ᵐ x ∂uniformAngle, x ∉ E := by
  rw [ae_iff,uniformAngle_apply]
  have h := (he.mono (inter_subset_left (s := E) (t := Ico 0 (2*π)))).measure_zero volume
  simp [h]

namespace CutFans
variable {K : Body} {P : PlanarLaw} (D : CutFans P K)

lemma weights (k i) : uniformAngle.real (D.label k ⁻¹' {i}) = D.F.gap k i / (2*π) := by
  rw [uniformAngle_real,D.preimage,Real.volume_real_Ico,stop,add_sub_cancel_left,
    max_eq_left ((D.F.order k).gap i).1.le]

lemma measure (i) : uniformAngle.real (Ioo (D.a i) (D.a i + D.δ i)) = D.δ i / (2*π) := by
  have hi : Ioo (D.a i) (D.a i + D.δ i) ⊆ Ico 0 (2*π) := fun _ hx =>
    ⟨(D.left i).trans hx.1.le,hx.2.trans_le (D.right i)⟩
  rw [uniformAngle_real,inter_eq_self_of_subset_left hi,Real.volume_real_Ioo,
    add_sub_cancel_left,max_eq_left (D.positive i).le]

end CutFans
end Polygon.CornerRate
