import Polygon.OrbitWordParamConePlanarSmooth

/-! # Global smooth extension of any temporal test by zero -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Panel
variable (W : Slab)

def strip (t : ℝ) := (Ioc W.lo W.hi).indicator W.χ t

lemma strip_inside {t : ℝ} (ht : t ∈ Ioc W.lo W.hi) :
    W.strip =ᶠ[𝓝 t] W.χ := by
  rcases ht.2.eq_or_lt with he|he
  · subst t
    filter_upwards [W.right] with t hv
    simp only [strip,indicator_apply,hv,ite_self]
  filter_upwards [Ioo_mem_nhds ht.1 he] with t hv using
    indicator_of_mem (Ioo_subset_Ioc_self hv) _

lemma strip_outside {t : ℝ} (ht : t ∉ Ioc W.lo W.hi) :
    W.strip =ᶠ[𝓝 t] fun _ => 0 := by
  rcases le_or_gt t W.lo with h|h
  · rcases h.eq_or_lt with rfl|h
    · filter_upwards [W.left] with t hv
      simp only [strip,indicator_apply,hv,ite_self]
    filter_upwards [eventually_lt_nhds h] with t hv
    exact indicator_of_notMem (show t ∉ Ioc W.lo W.hi from fun h => not_lt.mpr hv.le h.1) _
  have hh : W.hi < t := lt_of_not_ge fun he => ht ⟨h,he⟩
  filter_upwards [eventually_gt_nhds hh] with t hv
  exact indicator_of_notMem (show t ∉ Ioc W.lo W.hi from fun h => not_lt.mpr h.2 hv) _

lemma strip_smooth : ContDiff ℝ ∞ W.strip := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ Ioc W.lo W.hi
  · exact W.smooth.contDiffAt.congr_of_eventuallyEq (W.strip_inside ht)
  exact contDiffAt_const.congr_of_eventuallyEq (W.strip_outside ht)

def planarPacket (z : X) (t : ℝ) := W.strip t * phase (z.2 * (t-z.1))

lemma packet_smooth : ContDiff ℝ ∞ (Function.uncurry W.planarPacket) := by
  have hs := W.strip_smooth
  change ContDiff ℝ ∞ (fun a : X × ℝ => W.strip a.2 *
    Complex.exp (Complex.ofRealCLM (a.1.2 * (a.2-a.1.1)) * Complex.I))
  fun_prop

lemma packet_weight (z : X) (t : ℝ) :
    -deriv (W.planarPacket z) t = (Ioc W.lo W.hi).indicator (W.test 1 z.2 z.1).weight t := by
  by_cases ht : t ∈ Ioc W.lo W.hi
  · have he : W.planarPacket z =ᶠ[𝓝 t] (W.test 1 z.2 z.1).φ := by
      filter_upwards [W.strip_inside ht] with v hv
      simp only [planarPacket,test,div_one,hv]
    rw [indicator_of_mem ht,Sector.Test.weight,he.deriv_eq]
  have he : W.planarPacket z =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [W.strip_outside ht] with v hv
    simp only [planarPacket,hv,zero_mul]
  rw [indicator_of_notMem ht,he.deriv_eq,deriv_const,neg_zero]

end Slab


end Polygon.Transfer.NormalForm.Cone
