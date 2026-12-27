import Polygon.OrbitHexWaveSommerfeldDirect

/-! Both geometric and diffracted profiles are supported after the
corresponding arrival times. The weighted identities are Lebesgue
integrals on a common positive time axis. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet

variable {a r s D ω : ℝ}

lemma offset_integrable (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (f : ℝ → ℝ)
    (hi : IntegrableOn (fun q => exp (-(r*s/(2*a)*q)) * f q) (Ioi (0:ℝ))) :
    IntegrableOn (rayLaplace a r s f) (Ioi (0:ℝ)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (offset_deriv r s) (offset_inj hr hs) (fun q => exp (-(r*s/(2*a)*q)) * f q)
  rw [offset_image hr hs] at h
  apply ((h.mp hi).const_mul (r*s*exp (-((r+s)^2/(4*a))))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have he : -((r+s+t)^2/(4*a)) =
      -((r+s)^2/(4*a)) + -(r*s/(2*a) * Front.offset r s t) := by
    unfold Front.offset
    field_simp
    ring
  rw [smul_eq_mul,abs_of_pos (by positivity),rayLaplace,he,exp_add]
  field_simp

theorem emitted_integrable (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hω : 0 < ω) (ψ : ℝ) :
    IntegrableOn (fun t => testing a (r+s+t) * emitted ω ψ r s t) (Ioi (0:ℝ)) := by
  let f := average (Front.angularFactor (π/ω*π) (π*ψ/ω) (π/ω)⁻¹)
  let c := -2 / (4*π^2*(ω/π)*√2) / √(r*s) / (4*a*√(π*a))
  have hu : 0 < r*s/(2*a) := by positivity
  have hk : 0 < π/ω := by positivity
  have hi := (average_laplace (f:=Front.angularFactor (π/ω*π) (π*ψ/ω) (π/ω)⁻¹) hu
    (front_integrable hu hk _ _)).1
  apply ((offset_integrable ha hr hs f hi).const_mul c).congr
  filter_upwards with t
  rw [testing,emitted_eq,rayLaplace]
  unfold c f
  ring

def launch (D : ℝ) (f : ℝ → ℝ) := (Ioi D).indicator f

def geometricWave (D : ℝ) := launch D (direct D)

def diffractiveWave (ω ψ r s : ℝ) :=
  launch (r+s) (fun t => emitted ω ψ r s (t-(r+s)))

lemma launch_data {f : ℝ → ℝ} (_hD : 0 ≤ D) :
    (fun t => testing a t * launch D f t) =
      (Ioi D).indicator (fun t => testing a t * f t) := by
  funext t
  simp [launch,indicator_apply]

lemma launch_integral (a : ℝ) {f : ℝ → ℝ} (hD : 0 ≤ D) :
    (∫ t in Ioi (0:ℝ), testing a t * launch D f t) =
      (∫ t in Ioi D, testing a t * f t) := by
  rw [launch_data hD,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hD)]

lemma launch_integrable {f : ℝ → ℝ} (hD : 0 ≤ D)
    (h : IntegrableOn (fun t => testing a t * f t) (Ioi D)) :
    IntegrableOn (fun t => testing a t * launch D f t) (Ioi (0:ℝ)) := by
  rw [launch_data hD]
  exact (h.integrable_indicator measurableSet_Ioi).integrableOn

lemma shift (D : ℝ) (f : ℝ → ℝ) :
    ((∫ t in Ioi D, f t) = (∫ t in Ioi (0:ℝ), f (D+t))) ∧
    (IntegrableOn f (Ioi D) ↔ IntegrableOn (fun t => f (D+t)) (Ioi (0:ℝ))) := by
  have he : (fun t => D+t) '' Ioi (0:ℝ) = Ioi D := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact lt_add_of_pos_right D (mem_Ioi.mp hx)
    exact fun ht => ⟨t-D,mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp ht)),add_sub_cancel _ _⟩
  have hd (t : ℝ) (_ht : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t => D+t) (1:ℝ) (Ioi (0:ℝ)) t :=
    ((hasDerivAt_id' t).const_add D).hasDerivWithinAt
  have hi : InjOn (fun t => D+t) (Ioi (0:ℝ)) := fun _ _ _ _ h => add_left_cancel h
  simpa only [he,abs_one,one_smul] using And.intro
    (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi f)
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi f)

theorem geometricWave_heat (ha : 0 < a) (hD : 0 ≤ D) :
    (∫ t in Ioi (0:ℝ), testing a t * geometricWave D t) = exp (-(D^2/(4*a))) / (4*π*a) :=
  (launch_integral a hD).trans (direct_heat ha hD)

theorem geometricWave_integrable (ha : 0 < a) (hD : 0 ≤ D) :
    IntegrableOn (fun t => testing a t * geometricWave D t) (Ioi (0:ℝ)) :=
  launch_integrable hD (direct_integrable ha hD)

theorem diffractiveWave_heat (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hω : 0 < ω) (ψ : ℝ) :
    (∫ t in Ioi (0:ℝ), testing a t * diffractiveWave ω ψ r s t) =
      -(exp (-((r^2+s^2)/(4*a))) / (2*a*ω*π)) *
        diffraction (π/ω) (r*s/(2*a)) (π/ω*π) (π*ψ/ω) 0 := by
  rw [diffractiveWave,launch_integral a (add_pos hr hs).le,(shift _ _).1]
  simpa only [add_sub_cancel_left] using emitted_heat ha hr hs hω ψ

theorem diffractiveWave_integrable (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (hω : 0 < ω) (ψ : ℝ) :
    IntegrableOn (fun t => testing a t * diffractiveWave ω ψ r s t) (Ioi (0:ℝ)) := by
  apply launch_integrable (add_pos hr hs).le
  rw [(shift _ _).2]
  simpa only [add_sub_cancel_left] using emitted_integrable ha hr hs hω ψ

end Polygon.CornerRate.Angle.Sommerfeld
