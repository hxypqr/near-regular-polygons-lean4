import Polygon.CornerRateSector
import Polygon.CornerRateLine

/-! Area of a positive polygon in a regular normal fan. Normalized
support sectors have negligible overlaps and explicitly computed
cross-sections. -/

noncomputable section
namespace Polygon.CornerRate
open Set Tangential MeasureTheory Real

variable {n : ℕ} {h : ℝ → ℝ}

theorem sector_eq (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 ≤ width h i) (hp : ∀ i : Fin n, 0 < h (normal i)) (i : Fin n) :
    sector h i = coords (normal i) ⁻¹' wedge (h (normal i)) (leftEnd h i) (rightEnd h i) := by
  ext x
  let p := score h i x
  have ep : p = face (normal i) x / h (normal i) := score_def _ _ _
  have hi : p ∈ Ioc 0 1 ↔ face (normal i) x ∈ Ioc 0 (h (normal i)) := by
    rw [ep,mem_Ioc,mem_Ioc,div_le_one (hp i),lt_div_iff₀ (hp i),zero_mul]
  change (p ∈ Ioc 0 1 ∧ ∀ j : Fin n, score h j x ≤ p) ↔
    (face (normal i) x ∈ Ioc 0 (h (normal i)) ∧
      tangent (normal i) x ∈ Icc (face (normal i) x / h (normal i) * (-leftEnd h i))
        (face (normal i) x / h (normal i) * rightEnd h i))
  rw [← hi,← ep]
  apply and_congr_right
  intro hx
  have hp' : 0 < p := hx.1
  have he : face (normal i) (p⁻¹ • x) = h (normal i) := by
    rw [map_smul,smul_eq_mul]
    apply mul_left_cancel₀ hp'.ne'
    rw [← mul_assoc,mul_inv_cancel₀ hp'.ne',one_mul,ep,div_mul_cancel₀ _ (hp i).ne']
  have hs : (∀ j : Fin n, score h j x ≤ p) ↔ p⁻¹ • x ∈ shape n h := by
    change _ ↔ ∀ j : Fin n, face (normal j) (p⁻¹ • x) ≤ h (normal j)
    apply forall_congr'
    intro j
    rw [score_def,div_le_iff₀ (hp j),map_smul,smul_eq_mul,inv_mul_le_iff₀ hp']
  rw [hs,side_iff hn hh hw i _ he,map_smul,smul_eq_mul,mem_Icc,mem_Icc,
    le_inv_mul_iff₀ hp',inv_mul_le_iff₀ hp']

theorem area_positive (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 ≤ width h i) (hp : ∀ i : Fin n, 0 < h (normal i)) :
    volume.real (shape n h) = areaForm n h := by
  have hm (i : Fin n) : MeasurableSet (sector h i) := by
    rw [sector_eq hn hh hw hp]
    exact (coords_volume _).measurable (wedge_measurable _ _ _)
  have hv (i : Fin n) :
      volume (sector h i) = ENNReal.ofReal (h (normal i) * width h i / 2) := by
    have hw' := hw i
    rw [width_eq] at hw'
    rw [sector_eq hn hh hw hp,(coords_volume _).measure_preimage
      (wedge_measurable _ _ _).nullMeasurableSet,wedge_volume (hp i) hw',width_eq]
  have hf : Pairwise (Function.onFun (AEDisjoint volume) (fun i : Fin n => sector h i)) :=
    fun _ _ hij => sector_aeDisjoint hn hp hij
  rw [Measure.real_def,measure_congr (sector_cover hn hp),measure_iUnion₀ hf
    (fun i => (hm i).nullMeasurableSet),tsum_fintype,ENNReal.toReal_sum
      (fun i _ => by rw [hv]; exact ENNReal.ofReal_ne_top),areaForm,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hv,ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hp i).le (hw i)) (by norm_num))]

end Polygon.CornerRate
