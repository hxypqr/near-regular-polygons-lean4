import Polygon.CapacityArcData

/-! The reference arc only needs a positive midpoint and a uniform
Lipschitz estimate. Its endpoints have Dirichlet value zero. -/
noncomputable section
namespace Polygon.Capacity.Arc
open Real Set
open scoped NNReal

def width (δ : ℝ) (L : ℝ≥0) : ℝ := min (π/4) ((δ/2)/(L+1:ℝ))

variable {δ : ℝ} {L : ℝ≥0} {f : ℝ → ℝ}

lemma width_pos (hδ : 0 < δ) (L : ℝ≥0) :
    0 < π/2 - width δ L ∧ π/2 - width δ L < π/2 + width δ L ∧
      π/2 + width δ L < π := by
  have hw : 0 < width δ L := by unfold width; positivity
  have hm : width δ L ≤ π/4 := min_le_left ..
  exact ⟨by linarith [pi_pos],by linarith,by linarith [pi_pos]⟩

structure PositiveArc (f : ℝ → ℝ) (δ : ℝ) (L : ℝ≥0) : Prop where
  lip : LipschitzOnWith L f (Icc 0 π)
  nonneg : ∀ t ∈ Icc 0 π, 0 ≤ f t
  left : f 0 = 0
  mid : δ ≤ f (π/2)

lemma PositiveArc.upper (h : PositiveArc f δ L) (t : ℝ) (ht : t ∈ Icc 0 π) :
    f t ≤ L*π := by
  have hx := h.lip.dist_le_mul t ht 0 (left_mem_Icc.mpr pi_pos.le)
  rw [h.left,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
    abs_of_nonneg ht.1,abs_of_nonneg (h.nonneg _ ht)] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)

lemma PositiveArc.lower (h : PositiveArc f δ L) (hδ : 0 < δ) :
    ∀ t ∈ Icc (π/2-width δ L) (π/2+width δ L), δ/2 ≤ f t := by
  obtain ⟨ha,_,hb⟩ := width_pos hδ L
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) π := ⟨ha.le.trans ht.1,ht.2.trans hb.le⟩
  have hm : π/2 ∈ Icc (0:ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  have hdist : dist t (π/2) ≤ width δ L := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hw : width δ L ≤ (δ/2) / (L+1:ℝ) := min_le_right ..
  have hc := (le_div_iff₀ (by positivity : (0:ℝ) < L + 1)).mp (hdist.trans hw)
  have hx := h.lip.dist_le_mul t ht' _ hm
  rw [Real.dist_eq (f t)] at hx
  linarith [(abs_le.mp hx).1,h.mid,dist_nonneg (x := t) (y := π/2)]

end Polygon.Capacity.Arc
