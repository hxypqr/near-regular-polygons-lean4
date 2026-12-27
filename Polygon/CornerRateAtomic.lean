import Polygon.CornerRateMeshArea
import Polygon.CornerRateNormalDisk

/-! Atomic measures of the evenly spaced supporting polygons.
Their masses are controlled by testing against the unit disk. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped NNReal ENNReal

variable {X Y : Set Plane}

def meshAtom (X : Set Plane) (k : ℕ) (i : Fin (meshSize k)) :=
  ENNReal.ofReal (width (support X) i) • Measure.dirac (normal i)

def meshMeasure (X : Set Plane) (k : ℕ) : FiniteMeasure ℝ :=
  ⟨∑ i, meshAtom X k i,by
    haveI (i : Fin (meshSize k)) : IsFiniteMeasure (meshAtom X k i) := by
      constructor
      rw [meshAtom,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
      exact ENNReal.ofReal_lt_top
    infer_instance⟩

lemma mesh_integral (hX : Figure X) (k : ℕ) (f : ℝ → ℝ) :
    (∫ t, f t ∂(meshMeasure X k : Measure ℝ)) =
      ∑ i : Fin (meshSize k), width (support X) i * f (normal i) := by
  change (∫ t, f t ∂(∑ i, meshAtom X k i)) = _
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    have hw : 0 ≤ width (support X) i :=
      width_nonneg hX.compact hX.nonempty (turn_mem (mesh_three k)) (turn_mem (mesh_three k)) _
    rw [meshAtom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hw,smul_eq_mul]
  intro i _
  exact (integrable_dirac (by simp : ‖f (normal i)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top

lemma mesh_mass (hX : Figure X) (k) :
    ((meshMeasure X k).mass : ℝ) = pairing (meshSize k) X unitDisk := by
  have hi := mesh_integral hX k (support unitDisk)
  change (meshMeasure X k : Measure ℝ).real univ = _
  unfold pairing unitDisk at *
  simp_rw [unit_support] at *
  simpa using hi

lemma mesh_normal_mem (k : ℕ) (i : Fin (meshSize k)) : normal i ∈ Icc 0 (2*π) := by
  have hn := mesh_three k
  have hp : 0 < (meshSize k : ℝ) := by exact_mod_cast (show 0 < meshSize k by omega)
  have hi : (i.val:ℝ) + 1 ≤ meshSize k := by exact_mod_cast i.isLt
  rw [normal,turn]
  refine ⟨by positivity,?_⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hi pi_pos.le,pi_pos]

lemma mesh_outside (X : Set Plane) (k : ℕ) : meshMeasure X k (Icc 0 (2*π))ᶜ = 0 := by
  rw [FiniteMeasure.coeFn_def]
  change ((∑ i, meshAtom X k i) (Icc 0 (2*π))ᶜ).toNNReal = 0
  rw [Measure.finsetSum_apply,Finset.sum_eq_zero]
  · rfl
  intro i _
  simp [meshAtom,Measure.smul_apply,mesh_normal_mem k i]

end Polygon.CornerRate
