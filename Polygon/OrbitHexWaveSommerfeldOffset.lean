import Polygon.OrbitHexWaveConeLag

/-! The physical positive delay t from arrival r+s is conjugate to
the Laplace variable by the exact front offset. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory Hexagon.Packet.Front

variable {a r s : ℝ}

lemma offset_inj (hr : 0 < r) (hs : 0 < s) :
    InjOn (offset r s) (Ioi (0:ℝ)) := by
  intro x hx y hy h
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  unfold offset at h
  field_simp at h
  have he : (r+s+x)^2 = (r+s+y)^2 := by linarith
  linarith [(sq_eq_sq₀ (show 0 ≤ r+s+x by positivity) (show 0 ≤ r+s+y by positivity)).mp he]

lemma offset_image (hr : 0 < r) (hs : 0 < s) :
    offset r s '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
  ext q
  constructor
  · rintro ⟨y,(hy : 0 < y),rfl⟩
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (lt_add_of_pos_right _ hy)
      (by positivity : 0 ≤ r+s) (by decide : (2:ℕ) ≠ 0))) (by positivity)
  intro hq
  change 0 < q at hq
  have h : r+s < √((r+s)^2 + q*(2*r*s)) :=
    (lt_sqrt (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
  refine ⟨_,sub_pos.mpr h,?_⟩
  rw [offset,add_sub_cancel,sq_sqrt (by positivity),add_sub_cancel_left,mul_div_cancel_right₀ _
    (by positivity)]

lemma offset_deriv (r s y : ℝ) (_hy : y ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt (offset r s) ((r+s+y)/(r*s)) (Ioi (0:ℝ)) y := by
  have he := (((((hasDerivAt_id' y).const_add (r+s)).pow 2).sub_const ((r+s)^2)).div_const
    (2*r*s)).hasDerivWithinAt (s:=Ioi (0:ℝ))
  rw [show (r+s+y)/(r*s) = (↑(2:ℕ):ℝ) * (r+s+y)^(2-1:ℕ) * 1 / (2*r*s) by
    norm_num [div_eq_mul_inv,mul_inv_rev]
    ring]
  exact he

def rayLaplace (a r s : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  (r+s+t) * exp (-((r+s+t)^2/(4*a))) * f (offset r s t)

theorem offset_laplace (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), rayLaplace a r s f t) = r*s*exp (-((r+s)^2/(4*a))) *
      (∫ q in Ioi (0:ℝ), exp (-(r*s/(2*a)*q)) * f q) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (offset_deriv r s)
    (offset_inj hr hs) (fun q => exp (-(r*s/(2*a)*q)) * f q)
  rw [offset_image hr hs] at h
  rw [h,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  change 0 < t at ht
  have he : -((r+s+t)^2/(4*a)) =
      -((r+s)^2/(4*a)) + -(r*s/(2*a) * offset r s t) := by
    unfold offset
    field_simp
    ring
  rw [smul_eq_mul,abs_of_pos (by positivity),rayLaplace,he,exp_add]
  field_simp

end Polygon.CornerRate.Angle.Sommerfeld
