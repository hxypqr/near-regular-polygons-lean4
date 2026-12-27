import Polygon.CapacityBesselSlices
import Polygon.CapacitySeriesBoundary

/-! At an interior point of a sector the reconstructed wave has the
same two derivatives as the original polar solution. -/

noncomputable section
namespace Polygon.Capacity
open MeasureTheory Real Set Filter Topology
open scoped NNReal

structure BesselSector extends BesselTrace where
  field : ℝ → ℝ → ℝ
  slices : toBesselTrace.Slices field

namespace BesselSector
variable (T : BesselSector) {ρ r θ : ℝ}

def solution (ρ r θ : ℝ) := ρ^T.ν * T.field (r/ρ) (T.ν*θ)

def energyDensity (ρ r θ : ℝ) :=
  r * ‖(!₂[deriv (fun s => T.solution ρ s θ) r,
    deriv (T.solution ρ r) θ / r] : Plane)‖^2

lemma width_pos : 0 < π/T.ν := div_pos pi_pos (zero_lt_one.trans_le T.low)

lemma solution_eq (hρ : 0 < ρ) (hr : r ∈ Ioo 0 (ρ/2)) (ht : θ ∈ Ioo 0 (π/T.ν)) :
    T.solution ρ r θ = T.expansion.wave ρ r θ := by
  have hp := zero_lt_one.trans_le T.low
  apply T.slices.wave hρ hr.1 hr.2
  exact ⟨(mul_pos hp ht.1).le, by rw [mul_comm]; exact ((lt_div_iff₀ hp).mp ht.2).le⟩

lemma radial_eq (hρ : 0 < ρ) (hr : r ∈ Ioo 0 (ρ/2)) (ht : θ ∈ Ioo 0 (π/T.ν)) :
    (fun s => T.solution ρ s θ) =ᶠ[𝓝 r] fun s => T.expansion.wave ρ s θ := by
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  exact T.solution_eq hρ hs ht

lemma angle_eq (hρ : 0 < ρ) (hr : r ∈ Ioo 0 (ρ/2)) (ht : θ ∈ Ioo 0 (π/T.ν)) :
    T.solution ρ r =ᶠ[𝓝 θ] T.expansion.wave ρ r := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact T.solution_eq hρ hr hs

lemma energy_eq (hρ : 0 < ρ) (hr : r ∈ Ioo 0 (ρ/2)) (ht : θ ∈ Ioo 0 (π/T.ν)) :
    T.energyDensity ρ r θ = T.expansion.polarDensity ρ r θ := by
  obtain ⟨M,hM⟩ := T.uniform_bound
  rw [energyDensity,Expansion.polarDensity,(T.radial_eq hρ hr ht).deriv_eq,
    (T.angle_eq hρ hr ht).deriv_eq,(T.expansion.wave_radial hM hρ hr.1 hr.2 θ).deriv,
    (T.expansion.wave_angle hM hρ hr.1 hr.2 θ).deriv,mul_div_cancel_left₀ _ hr.1.ne']
  congr 3
  ext i
  fin_cases i <;> rfl

lemma integral_eq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (h : EqOn f g (Ioo a b)) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma integrable_transfer {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (h : EqOn f g (Ioo a b))
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf ⊢
  exact hf.congr_fun h measurableSet_Ioo

end BesselSector
end Polygon.Capacity
