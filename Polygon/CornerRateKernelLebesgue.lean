import Polygon.Basic

/-! At almost every point the integral of the oscillation on a disk
is little-o of the squared radius. Global integrability controls the
remaining radii with a constant depending on the point. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Filter MeasureTheory Metric Set Topology

variable {f : Plane → ℝ}

private lemma disk_area (x : Plane) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x r) = r^2 * volume.real (closedBall (0 : Plane) 1) := by
  simpa [Plane] using Measure.addHaar_real_closedBall' volume x hr.le

private lemma disk_oscillation (hf : Integrable f volume) (x : Plane) {r : ℝ} (hr : 0 < r) :
    (∫ y in closedBall x r, |f y - f x|) ≤
      (∫ y, |f y|) + r^2 * volume.real (closedBall (0 : Plane) 1) * |f x| := by
  have hc : IntegrableOn (fun _ => |f x|) (closedBall x r) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  calc
    _ ≤ ∫ y in closedBall x r, |f y| + |f x| := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
        (hf.abs.integrableOn.add hc) ?_
      exact Eventually.of_forall fun y => abs_sub _ _
    _ = (∫ y in closedBall x r, |f y|) +
        r^2 * volume.real (closedBall (0 : Plane) 1) * |f x| := by
      rw [integral_add hf.abs.integrableOn hc,setIntegral_const,smul_eq_mul,disk_area x hr]
    _ ≤ _ := add_le_add_left (setIntegral_le_integral hf.abs
      (Eventually.of_forall fun y => abs_nonneg _)) _

private lemma disk_limit (hf : Integrable f volume) :
    ∀ᵐ x ∂(volume : Measure Plane), Tendsto
      (fun r => (∫ y in closedBall x r, |f y - f x|) / r^2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    volume hf.locallyIntegrable 1] with x hx
  have hm : ∀ᶠ r in 𝓝[>] (0:ℝ), x ∈ closedBall x (1 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mem_closedBall_self (by positivity)
  have h := hx (fun _ : ℝ => x) (fun r => r) tendsto_id hm
  have ht := h.const_mul (volume.real (closedBall (0 : Plane) 1))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Real.norm_eq_abs]
  rw [← measure_smul_setAverage _ measure_closedBall_lt_top.ne,
    disk_area x hr,smul_eq_mul]
  field_simp

theorem lebesgue (hf : Integrable f volume) :
    ∀ᵐ x ∂(volume : Measure Plane),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
        (∫ y in closedBall x r, |f y - f x|) ≤ C * r^2) ∧
      Tendsto (fun r => (∫ y in closedBall x r, |f y - f x|) / r^2)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  filter_upwards [disk_limit hf] with x hx
  obtain ⟨δ,hδ,hs⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    (hx.eventually_lt_const zero_lt_one)
  let B := ∫ y, |f y|
  let V := volume.real (closedBall (0 : Plane) 1)
  have hB : 0 ≤ B := integral_nonneg (fun y => abs_nonneg _)
  let C := max 1 (B/δ^2 + V * |f x|)
  refine ⟨⟨C,zero_le_one.trans (le_max_left ..),?_⟩,hx⟩
  intro r hr
  rcases lt_or_ge r δ with h | h
  · exact (div_le_iff₀ (by positivity : 0 < r^2)).mp
      ((hs ⟨hr,h⟩).le.trans (le_max_left ..))
  refine (disk_oscillation hf x hr).trans ?_
  calc
    B + r^2 * V * |f x| ≤ B/δ^2 * r^2 + r^2 * V * |f x| := by
      apply add_le_add_left
      calc
        B = B/δ^2 * δ^2 := (div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h 2) (by positivity)
    _ = (B/δ^2 + V * |f x|) * r^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

end Polygon.CornerRate.Kernel
