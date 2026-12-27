import Polygon.OrbitSpatialExactStationary

/-! # Uniform rates with the square-root scale of every direct image restored -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
variable {k : ℕ} {h : ℝ} {a : Variables k → ℂ}

variable {d m : ℕ} {R M : ℝ}

def base (k : ℕ) := (2*π)^(((k:ℝ)+1)/2 - 1)

theorem scale (hc : d + m = k + 1) (hh : 0 < h) :
    ((√h)⁻¹)^d * amplitude k h = base k * h^((m:ℝ)/2-1) := by
  have he : (d:ℝ) + m = (k:ℝ) + 1 := by exact_mod_cast hc
  rw [amplitude,Real.mul_rpow (by positivity) hh.le,base,mul_left_comm,
    Real.sqrt_eq_rpow,inv_pow,← Real.rpow_mul_natCast hh.le,
    ← Real.rpow_neg hh.le,← Real.rpow_add hh]
  congr 2
  linarith

def measured (d : ℕ) (a : Variables k → ℂ) (h : ℝ) :=
  (√h:ℂ)⁻¹^d * normalized a h

def mainTerm (m : ℕ) (a : Variables k → ℂ) (h : ℝ) :=
  (base k * h^((m:ℝ)/2-1)) •
    (phase (((k:ℝ)+1)*π/4) * ∫ r, a (axis k r))

theorem scaled_jet (hc : d + m = k + 1) (ha : Integrable a) (J : Jet R M (marginal a))
    (hh : 0 < h) :
    ‖measured d a h - mainTerm m a h‖ ≤ base k * jetConstant k R M * h^((m:ℝ)/2) := by
  have he : mainTerm m a h =
      (√h:ℂ)⁻¹^d * stationaryTerm k h (∫ r, a (axis k r)) := by
    rw [mainTerm,← scale hc hh,stationaryTerm,Complex.real_smul,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,mul_assoc]
  rw [he,measured,← mul_sub,norm_mul,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (stationary_jet ha J hh) (by positivity)).trans_eq ?_
  rw [← mul_assoc,scale hc hh,Real.rpow_sub_one hh.ne']
  field_simp

theorem scaled_rate (hc : d + m = k + 1)
    {A : ℝ → ℝ → Variables k → ℂ}
    (H : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      Integrable (A h s) ∧ Jet R M (marginal (A h s))) :
    Rate ((m:ℝ)/2) (fun h s => measured d (A h s) h - mainTerm m (A h s) h) := by
  refine ⟨base k * jetConstant k R M,?_⟩
  filter_upwards [H,self_mem_nhdsWithin] with h hA (hh : 0 < h) s hs
  exact scaled_jet hc (hA s hs).1 (hA s hs).2 hh

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
