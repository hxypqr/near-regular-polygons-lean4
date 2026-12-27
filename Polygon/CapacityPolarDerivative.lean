import Polygon.CapacityDerivatives
import Polygon.CapacityCorner

/-! The actual polar derivatives of the sector expansion. A common
factor R⁻ν is absorbed into the Fourier coefficients so that the
unnormalized eigenfunction has leading power r^ν. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Real

variable (S : Expansion) {C R r : ℝ}

def value (R r θ : ℝ) := S.G (r/R) (S.ν*θ)
def gradient (R r θ : ℝ) : Plane :=
  !₂[S.radialPart (r/R) (S.ν*θ)/R,S.transverse (r/R) (S.ν*θ)/R]

def wave (R r θ : ℝ) := r^(S.ν) * sin (S.ν*θ) * S.value R r θ

def polar (R r θ : ℝ) :=
  polarGradient S.ν r θ (S.value R r θ) (S.gradient R r θ)

lemma scaled (hR : 0 < R) (hr : 0 < r) (hs : r < R/2) :
    0 < r/R ∧ r/R < 1/2 :=
  ⟨by positivity,(div_lt_iff₀ hR).mpr (by linarith)⟩

lemma value_radial (hc : ∀ j, |S.coeff j| ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hs : r < R/2) (θ : ℝ) :
    HasDerivAt (fun s => S.value R s θ) (S.gradient R r θ 0) r := by
  obtain ⟨hx,hx'⟩ := scaled hR hr hs
  have hd := (S.dx hc hx hx' (S.ν*θ)).comp r ((hasDerivAt_id' r).div_const R)
  rw [← mul_div_assoc,mul_one] at hd
  exact hd

lemma value_angle (hc : ∀ j, |S.coeff j| ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hs : r < R/2) (θ : ℝ) :
    HasDerivAt (S.value R r) (r*S.gradient R r θ 1) θ := by
  obtain ⟨hx,hx'⟩ := scaled hR hr hs
  have hd := (S.dt hc hx hx'.le (S.ν*θ)).comp θ ((hasDerivAt_id' θ).const_mul S.ν)
  have hν := S.low
  convert! hd using 1
  change r * (S.transverse (r/R) (S.ν*θ)/R) = _
  field_simp

theorem wave_radial (hc : ∀ j, |S.coeff j| ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hs : r < R/2) (θ : ℝ) :
    HasDerivAt (fun s => S.wave R s θ) (S.polar R r θ 0) r := by
  have hd := ((((hasDerivAt_id' r).rpow_const (p := S.ν) (Or.inl hr.ne')).mul_const
    (sin (S.ν*θ))).mul (S.value_radial hc hR hr hs θ))
  convert! hd using 1
  simp only [polar,polarGradient,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  change r^(S.ν-1) * ((S.ν*S.value R r θ)*sin (S.ν*θ) +
    (r*sin (S.ν*θ))*S.gradient R r θ 0) = _
  have he : r^S.ν = r^(S.ν-1)*r := by rw [← Real.rpow_add_one hr.ne',sub_add_cancel]
  rw [he]
  ring

theorem wave_angle (hc : ∀ j, |S.coeff j| ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hs : r < R/2) (θ : ℝ) :
    HasDerivAt (S.wave R r) (r*S.polar R r θ 1) θ := by
  have hd := ((((hasDerivAt_id' θ).const_mul S.ν).sin.const_mul (r^S.ν)).mul
    (S.value_angle hc hR hr hs θ))
  convert! hd using 1
  simp only [polar,polarGradient,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  change r * (r^(S.ν-1) * ((S.ν*S.value R r θ)*cos (S.ν*θ) +
    (r*sin (S.ν*θ))*S.gradient R r θ 1)) = _
  have he : r^S.ν = r^(S.ν-1)*r := by rw [← Real.rpow_add_one hr.ne',sub_add_cancel]
  rw [he]
  ring

end Polygon.Capacity.Expansion
