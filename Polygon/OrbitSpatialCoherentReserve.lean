import Polygon.OrbitSpatialCoherentDilate

/-! # Reserve a positive power of h in the separation of momentum scales -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail
def reserve (m : ℕ) := (1/2-angleExponent m)/2

lemma reserve_pos (m : ℕ) : 0 < reserve m := by
  unfold reserve angleExponent
  rw [sub_sub_cancel]
  positivity

lemma reserve_eq (m : ℕ) {h : ℝ} (hh : 0 < h) :
    √h = h^reserve m * (h^reserve m * h^angleExponent m) := by
  rw [←Real.rpow_add hh,←Real.rpow_add hh,Real.sqrt_eq_rpow]
  congr 1
  unfold reserve
  ring

lemma reserve_small (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 2*π*√h ≤ h^reserve m * (c * h^angleExponent m) := by
  have hl : Tendsto (fun h : ℝ => h^reserve m) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (reserve_pos m).ne'] using
      ((Real.continuous_rpow_const (q:=reserve m) (reserve_pos m).le).continuousWithinAt
        (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  filter_upwards [hl.eventually (gt_mem_nhds (by positivity : 0 < c/(2*π))),
    self_mem_nhdsWithin] with h hu hh
  change 0 < h at hh
  change h^reserve m < c/(2*π) at hu
  rw [lt_div_iff₀ (by positivity)] at hu
  rw [reserve_eq m hh]
  calc
    _ = h^reserve m * (h^reserve m * (2*π) * h^angleExponent m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu.le
      (by positivity)) (by positivity)

end Polygon.Transfer.NormalForm.Sectors.Coherent
