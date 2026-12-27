import Polygon.OrbitSpatialWaveTubeFields

/-! # A local velocity estimate on a short time interval
The second time derivative is the spatial Laplacian on a free wave. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


lemma velocity_difference {f g l : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hv : ∀ t, HasDerivAt g (l t) t)
    {t h A B : ℝ} (hh : 0 < h) (hf : ‖f t‖ ≤ A) (hf' : ‖f (t+h)‖ ≤ A)
    (hl : ∀ s ∈ Icc t (t+h), ‖l s‖ ≤ B) :
    h*‖g t‖ ≤ 2*A + B*h*h := by
  have ht : t ∈ Icc t (t+h) := left_mem_Icc.mpr (le_add_of_nonneg_right hh.le)
  have ht' : t+h ∈ Icc t (t+h) := right_mem_Icc.mpr ht.2
  have hB := (norm_nonneg _).trans (hl _ ht)
  have hm (s) (hs : s ∈ Icc t (t+h)) : ‖g s - g t‖ ≤ B*h := by
    have hc := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hv u).hasDerivWithinAt) hl ht hs
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1)] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hB)
  let F := fun s => f s - (s-t) • g t
  have hF (s : ℝ) : HasDerivAt F (g s - g t) s := by
    simpa only [F,Pi.sub_def,one_smul] using! (hd s).sub (((hasDerivAt_id' s).sub_const t).smul_const (g t))
  have he := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hF u).hasDerivWithinAt) hm ht ht'
  simp only [F,add_sub_cancel_left,sub_self,zero_smul,sub_zero,Real.norm_of_nonneg hh.le] at he
  have hn := norm_sub_le (f (t+h) - f t) (f (t+h) - h • g t - f t)
  rw [show f (t+h)-f t-(f (t+h)-h • g t-f t) = h • g t by abel,norm_smul,
    Real.norm_of_nonneg hh.le] at hn
  exact hn.trans (add_le_add ((norm_sub_le _ _).trans (by linarith)) he)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

