import Polygon.OrbitSpatialExactSheetRate

/-! # Finite patches for a family of reflected sheets

Pieces are combined before any derivative bounds are imposed. This
permits cancellation of jumps across the faces of neighboring charts. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
variable {k : ℕ} {h : ℝ} {a : Variables k → ℂ}

variable {ι E : Type} [MeasureSpace E]

structure Atlas (k : ℕ) (ι E : Type) [MeasureSpace E] where
  count : ι → ℕ
  chart : ∀ i, Fin (count i) → Chart k E
  piece : ∀ i, Fin (count i) → E → ℂ

namespace Atlas
variable (D : Atlas k ι E) (L : Finset ι) (f : ι → E → ℂ)

def Valid :=
  ∀ i ∈ L, (∀ᵐ v, ∑ j, D.piece i j v = f i v) ∧
    ∀ j, Integrable (D.piece i j) ∧ (D.chart i j).Covers (D.piece i j) ∧
      Integrable ((D.chart i j).density (D.piece i j))

def combined (v : Variables k) :=
  ∑ i ∈ L, ∑ j, (D.chart i j).density (D.piece i j) v

def reduced (h : ℝ) (v : Variables k) :=
  (phase (energy v / h))⁻¹ * D.combined L v

def axisIntegral := ∫ r, D.combined L (axis k r)

theorem reduced_axis (h : ℝ) (r : ℝ × ℝ) :
    D.reduced L h (axis k r) = D.combined L (axis k r) := by
  rw [reduced,← energy_coordinates,axis_coordinates]
  simp [Q,phase]

variable {D L f}

theorem Valid.integrable (H : D.Valid L f) (h : ℝ) : Integrable (D.reduced L h) := by
  have hi : Integrable (D.combined L) :=
    integrable_finsetSum L fun i hi => integrable_finsetSum _ fun j _ => ((H i hi).2 j).2.2
  have hc : Continuous (fun v : Variables k => phase (energy v / h)) := by
    unfold energy pair phase
    fun_prop
  have he := hc.inv₀ (fun _ => Complex.exp_ne_zero _)
  exact hi.norm.mono' (he.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun v => by
      change ‖(phase (energy v / h))⁻¹ * D.combined L v‖ ≤ ‖D.combined L v‖
      simp [norm_phase])

theorem Valid.change (H : D.Valid L f) (h : ℝ) :
    (∑ i ∈ L, ∫ v, f i v) = ∫ v, phase (energy v / h) * D.reduced L h v := by
  have he : (fun v => phase (energy v / h) * D.reduced L h v) = D.combined L := by
    ext v
    rw [reduced,mul_inv_cancel_left₀ (show phase (energy v/h) ≠ 0 from Complex.exp_ne_zero _)]
  rw [he]
  unfold combined
  rw [integral_finsetSum L (fun i hi =>
    integrable_finsetSum _ fun j _ => ((H i hi).2 j).2.2)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← integral_congr_ae (H i hi).1,integral_finsetSum _ (fun j _ => ((H i hi).2 j).1),
    integral_finsetSum _ (fun j _ => ((H i hi).2 j).2.2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [(D.chart i j).change _ ((H i hi).2 j).2.1 h]
  apply integral_congr_ae
  filter_upwards with v
  rw [Chart.reduced,mul_inv_cancel_left₀ (show phase (energy v/h) ≠ 0 from Complex.exp_ne_zero _)]

end Atlas
end Polygon.Transfer.NormalForm.Sectors.Longitudinal
