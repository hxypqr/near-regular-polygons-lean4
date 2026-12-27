import Polygon.OrbitSeamDisk

/-! # Exact integration across any simultaneous collection of seam cuts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Seam
open Real MeasureTheory Set Metric Shear Shear.Billiard OrbitMark Coherent.Moving
open Hexagon.Packet Hexagon.Packet.Spectral Longitudinal
open scoped Classical
variable {n k : ℕ} [NeZero n] {K : Body} {z : space n}
    {X : Fin (k+1) → Plane} {r : ℝ} {m : Fin (k+1) → Option (Fin n)}
    {f : CycleSpace k → ℂ}

theorem full_disk (hc : ∀ i, diskChart z K (X i) r (m i))
    (hf : Integrable f) (hs : ∀ v, f v ≠ 0 → ∀ i, v.1 i ∈ ball (X i) r) :
    (∑ S ∈ (seams m).powerset, ∫ v in physical K k, f (reflect z m S v)) =
      ∫ v, f v := by
  let g := fun S => (reflect z m S ⁻¹' physical K k).indicator f
  have hm (S) : MeasurableSet (reflect z m S ⁻¹' physical K k) :=
    measurable_physical.preimage (reflect z m S).measurable
  have h (S) : (∫ v in physical K k, f (reflect z m S v)) = ∫ v, g S v := by
    rw [← integral_indicator measurable_physical,
      ← (preserving (m:=m) (z:=z) S).integral_comp' (g S)]
    apply integral_congr_ae
    filter_upwards with v
    simp only [g,indicator,mem_preimage,twice]
  simp_rw [h]
  rw [← integral_finsetSum _ (fun S _ => hf.indicator (hm S))]
  apply integral_congr_ae
  filter_upwards [off_wall K k] with v hv
  by_cases he : f v = 0
  · simp [indicator,he]
  obtain ⟨ho,hu⟩ := unique hc (hs v he) hv
  rw [Finset.sum_eq_single_of_mem (outside K v) ho]
  · apply indicator_of_mem
    exact (hu _ ho).mpr rfl
  intro S hS hn
  apply indicator_of_notMem
  exact fun hh => hn ((hu _ hS).mp hh).symm

theorem split_mass {d : ℕ} {h : ℝ} {φ : CycleSpace k → ℝ} {a : CycleSpace k → ℂ}
    (hc : ∀ i, diskChart z K (X i) r (m i))
    (hf : Integrable (fun v => phase (φ v / h) * a v))
    (hs : ∀ v, a v ≠ 0 → ∀ i, v.1 i ∈ ball (X i) r) :
    (∑ S ∈ (seams m).powerset,
      CornerPlan.physicalMass k d (φ ∘ reflect z m S)
        ((physical K k).indicator (a ∘ reflect z m S)) h) =
      CornerPlan.physicalMass k d φ a h := by
  have he := full_disk hc hf (fun v hv => hs v (right_ne_zero_of_mul hv))
  unfold CornerPlan.physicalMass
  rw [← Finset.mul_sum,← Finset.mul_sum,← he]
  congr 2
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← integral_indicator measurable_physical]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hx : v ∈ physical K k <;> simp [hx]

end Polygon.Transfer.NormalForm.Sectors.Seam
