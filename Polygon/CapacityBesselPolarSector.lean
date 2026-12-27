import Polygon.CapacityBesselProjection

/-! A polar Dirichlet solution supplies the normalized sector data.
Clamping the angular variable only changes points outside the sector. -/

noncomputable section
namespace Polygon.Capacity.Bessel.Polar
open Arc Real Set Filter Topology

variable {u : ℝ → ℝ → ℝ} {ν τ r t ρ : ℝ}

def extend (u : ℝ → ℝ → ℝ) (r t : ℝ) := u r (clip π t)

lemma extend_cont (h : Polar ν τ u) (hr : r ∈ Icc (0:ℝ) 1) : Continuous (extend u r) :=
  (section_cont h.continuous hr).comp_continuous (clip_continuous π) (clip_mem pi_pos.le)

lemma ext_radial (h : Polar ν τ u) (n : ℕ) :
    Radial (((n:ℝ)+1)*ν) τ (fun r => Arc.coeff (extend u r) n) := by
  have he : (fun r => Arc.coeff (extend u r) n) = fun r => Arc.coeff (u r) n := by
    funext x
    exact coeff_congr (fun t ht => congrArg (u x) (clip_eq ht)) n
  rw [he]
  exact h.radial n

def sector (h : Polar ν τ u) (hl : 1 ≤ ν) (hh : ν ≤ 4) (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) :
    BesselSector where
  ν := ν
  τ := τ
  low := hl
  high := hh
  nonneg := h₀
  small := h₁
  trace := extend u 1
  continuous := h.extend_cont (right_mem_Icc.mpr zero_le_one)
  field := extend u
  slices := ⟨fun _ hr => h.extend_cont (Ioo_subset_Icc_self hr),rfl,h.ext_radial⟩

theorem solution (h : Polar ν τ u) (hl : 1 ≤ ν) (hh : ν ≤ 4) (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1)
    (ht : ν*t ∈ Icc 0 π) :
    (h.sector hl hh h₀ h₁).solution ρ r t = ρ^ν * u (r/ρ) (ν*t) := by
  exact congrArg (ρ^ν * ·) (congrArg (u (r/ρ)) (clip_eq ht))

end Polygon.Capacity.Bessel.Polar
