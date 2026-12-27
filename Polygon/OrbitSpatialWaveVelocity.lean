import Polygon.OrbitSpatialWaveDuhamel
import Polygon.OrbitHexWaveSommerfeldMassOperator

/-! # Position and velocity for a spectrally filtered half-wave -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology Transfer
open scoped InnerProductSpace
variable {K : Body} {T t : ℝ}
open NormalForm.Cone Window
open scoped ContDiff
variable {C : Cutoff} {h : ℝ} {W : Slab}

def momentum (C : Cutoff) : Cutoff := by
  let f := fun p => C.band.weight p * p
  have hp (x : ℝ) (hx : f x ≠ 0) : 0 < x :=
    C.band.positive_freq x (left_ne_zero_of_mul hx)
  have h₀ (x : ℝ) : 0 ≤ f x := by
    by_cases hx : f x = 0
    · exact hx.ge
    exact mul_nonneg (C.band.nonneg x) (hp x hx).le
  have hn : ∃ p, f p ≠ 0 := by
    obtain ⟨x,hx⟩ := C.band.nonzero
    exact ⟨x,mul_ne_zero hx (C.band.positive_freq x hx).ne'⟩
  exact ⟨⟨f,C.band.continuous.mul continuous_id,C.band.compact.mul_right,h₀,hp,hn⟩,
    fun p h => (C.smooth p h).mul contDiffAt_id⟩

lemma momentum_away (hc : Away C) : Away (momentum C) := by
  obtain ⟨δ,hδ,ha⟩ := hc
  exact ⟨δ,hδ,fun p hp => ha p (left_ne_zero_of_mul (show C.band.weight p * p ≠ 0 from hp))⟩

lemma momentum_chi (C : Cutoff) (p : ℝ) : (momentum C).chi 3 p = p * C.chi 3 p := by
  change C.band.weight p * p * _ = p * (C.band.weight p * _)
  ring

def velocity (C : Cutoff) (h : ℝ) (v : Mass K) :=
  (-Complex.I / (h:ℂ)) • band K (momentum C) h v

lemma velocity_exact (hh : 0 < h) (C : Cutoff) (w v : Mass K) :
    VelocityError (band K C h w) v (v - velocity C h w) := by
  intro i
  have h₀ : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [coeff,coeff,coeff,inner_sub_right]
  have hu : ⟪basis K i, velocity C h w⟫_ℂ =
      (-Complex.I / (h:ℂ)) * ⟪basis K i, band K (momentum C) h w⟫_ℂ :=
    inner_smul_right (𝕜:=ℂ) (basis K i) (band K (momentum C) h w) (-Complex.I / (h:ℂ))
  rw [hu,
    diagonal_coord _ (band_basis K C h),diagonal_coord _ (band_basis K (momentum C) h),
    bandCoeff,bandCoeff,momentum_chi,Complex.ofReal_mul,Complex.ofReal_mul]
  field_simp
  ring

end Polygon.Hexagon.Packet.Spectral.Evolution
