import Polygon.CapacityHelmKernel
import Polygon.StrictAverage

/-! Basic bounds for a rescaled convolution, using only the area
of the supporting disk and the Lipschitz norm of its kernel. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff NNReal

variable {f η : Plane → ℝ} {x y : Plane} {r B : ℝ}

def raw (f η : Plane → ℝ) (x : Plane) (r : ℝ) :=
  ∫ y, f y * rescale η x r y

def avg (f : Plane → ℝ) (x : Plane) (r : ℝ) := ∫ y, f y * base x r y

lemma avg_eq (f : Plane → ℝ) (x : Plane) (r : ℝ) :
    avg f x r = raw f φ x r / r^2 := by
  simp only [avg,raw,base,← mul_div_assoc,integral_div]

lemma rescale_cont (hη : Continuous η) (x : Plane) (r : ℝ) :
    Continuous (rescale η x r) := hη.comp (by fun_prop)

lemma rescale_int (hf : Integrable f volume) (hη : Trials.Smooth η) (x : Plane) (r : ℝ) :
    Integrable (fun u => f u * rescale η x r u) := by
  obtain ⟨C,hC⟩ := hη.cp.exists_bound_of_continuous hη.cd.continuous
  exact hf.mul_bdd (rescale_cont hη.cd.continuous x r).aestronglyMeasurable
    (Eventually.of_forall fun _ => hC _)

lemma off (ho : ∀ {u}, 1 ≤ ‖u‖ → η u = 0) (hr : 0 < r) (hy : y ∉ closedBall x r) :
    rescale η x r y = 0 := by
  apply ho
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,le_inv_mul_iff₀ hr,mul_one]
  exact (not_le.mp (show ¬ ‖y-x‖ ≤ r by simpa [mem_closedBall,dist_eq_norm] using hy)).le

lemma area (x : Plane) (hr : 0 < r) : volume.real (closedBall x r) = r^2 * size 1 := by
  simpa [Plane,size,disk] using Measure.addHaar_real_closedBall' volume x hr.le

lemma raw_bound (hf : Integrable f volume) (hη : Trials.Smooth η)
    (ho : ∀ {u}, 1 ≤ ‖u‖ → η u = 0) (hr : 0 < r)
    (hb : ∀ᵐ p ∂volume, p ∈ closedBall x r → ‖f p‖ ≤ B)
    {C : ℝ} (hC : ∀ u, ‖η u‖ ≤ C) :
    ‖raw f η x r‖ ≤ r^2 * size 1 * (B*C) := by
  unfold raw
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x r)
    (fun _ h => by rw [off ho hr h,mul_zero])]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he : (∫ _ in closedBall x r, B*C) = r^2 * size 1 * (B*C) := by
    rw [setIntegral_const,area _ hr,smul_eq_mul]
  rw [← he]
  refine integral_mono_ae (rescale_int hf hη x r).integrableOn.norm
    (integrableOn_const measure_closedBall_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae hb] with p hp hb'
  rw [norm_mul]
  exact mul_le_mul (hb' hp) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hb' hp))

lemma raw_lip (hf : Integrable f volume) (hη : Trials.Smooth η)
    (ho : ∀ {u}, 1 ≤ ‖u‖ → η u = 0) (hr : 0 < r) (hB : 0 ≤ B)
    (hb : ∀ᵐ p ∂volume, p ∈ closedBall x r ∪ closedBall y r → ‖f p‖ ≤ B)
    {C : ℝ≥0} (hC : LipschitzWith C η) :
    ‖raw f η x r - raw f η y r‖ ≤ 2 * size 1 * B * C * dist x y * r := by
  let A := closedBall x r ∪ closedBall y r
  let G (u : Plane) := f u * rescale η x r u - f u * rescale η y r u
  have hA : IsCompact A := (isCompact_closedBall x r).union (isCompact_closedBall y r)
  have hi : Integrable G := (rescale_int hf hη x r).sub (rescale_int hf hη y r)
  have hs (p) (hp : p ∉ A) : G p = 0 := by
    unfold G
    rw [off ho hr (show p ∉ closedBall x r from fun h => hp (Or.inl h)),
      off ho hr (show p ∉ closedBall y r from fun h => hp (Or.inr h)),sub_self]
  unfold raw
  rw [← integral_sub (rescale_int hf hη x r) (rescale_int hf hη y r),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine (norm_integral_le_integral_norm _).trans ?_
  let D := B * (C * (r⁻¹ * dist x y))
  calc
    _ ≤ ∫ _ in A, D := by
      refine integral_mono_ae hi.integrableOn.norm (integrableOn_const hA.measure_ne_top) ?_
      filter_upwards [ae_restrict_mem hA.measurableSet,ae_restrict_of_ae hb] with p hp hb'
      change ‖G p‖ ≤ D
      unfold G
      rw [← mul_sub,norm_mul,← dist_eq_norm_sub]
      apply mul_le_mul (hb' hp) _ dist_nonneg hB
      refine (hC.dist_le_mul _ _).trans_eq ?_
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
        sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm y x]
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul]
      have ha : volume.real A ≤ r^2*size 1 + r^2*size 1 := by
        simpa only [area _ hr] using measureReal_union_le (μ := volume) (closedBall x r) (closedBall y r)
      refine (mul_le_mul_of_nonneg_right ha (show 0 ≤ D by unfold D; positivity)).trans_eq ?_
      unfold D
      field_simp
      ring

end Polygon.Strict.Helm
