import Polygon.OrbitAnglePolar
import Polygon.BridgeWedge
import Polygon.CornerRateOuter

/-! # Coordinates of a bridge at a positive height above the first wall -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

variable {δ x ε : ℝ}

lemma wedge_coordinates (δ : ℝ) (hx : 0 < x) (ε : ℝ) :
    Angle.distances δ (arctan ((sqrt 2*ε)/x),(Wedge.polar x (sqrt 2*ε))^2/2) =
      (ε, sin δ * (x/sqrt 2) + cos δ * ε) := by
  let y := sqrt 2 * ε
  let r := Wedge.polar x y
  have hr : 0 < r := by unfold r Wedge.polar; positivity
  have hc : 0 < cos (arctan (y/x)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  have he : sin (arctan (y/x)) * x = y * cos (arctan (y/x)) := by
    have ht := tan_arctan (y/x)
    rw [tan_eq_sin_div_cos,div_eq_div_iff hc.ne' hx.ne'] at ht
    exact ht
  have hq : r^2 = x^2 + y^2 := by rw [show r = sqrt (x^2+y^2) from rfl,sq_sqrt (by positivity)]
  have h₁ : r * cos (arctan (y/x)) = x := by
    apply (sq_eq_sq₀ (mul_pos hr hc).le hx.le).mp
    rw [mul_pow,hq]
    linear_combination x^2 * sin_sq_add_cos_sq (arctan (y/x)) -
      (sin (arctan (y/x))*x + y*cos (arctan (y/x))) * he
  have h₂ : r * sin (arctan (y/x)) = y := by
    apply mul_right_cancel₀ hx.ne'
    rw [mul_assoc,he,mul_left_comm,h₁]
  change (sqrt (r^2/2) * sin (arctan (y/x)), sqrt (r^2/2) * sin (δ+arctan (y/x))) = _
  rw [sqrt_div (sq_nonneg _),sqrt_sq hr.le,sin_add]
  apply Prod.ext
  · dsimp only
    rw [div_mul_eq_mul_div,h₂]
    unfold y
    field_simp
  dsimp only
  rw [div_mul_eq_mul_div,mul_add,mul_left_comm r (sin δ),mul_left_comm r (cos δ),h₁,h₂]
  unfold y
  field_simp

lemma wedge_angle (hd : δ ∈ Ioo 0 π) (hx : 0 < x) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), arctan ((sqrt 2*ε)/x) ∈ Ioo 0 (π-δ) := by
  have hl : Tendsto (fun ε : ℝ => arctan ((sqrt 2*ε)/x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun ε : ℝ => arctan ((sqrt 2*ε)/x)) by
      fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds (sub_pos.mpr hd.2))]
    with ε (hε : 0 < ε) he
  exact ⟨arctan_pos.mpr (by positivity),he⟩

lemma turn_ratio {n : ℕ} (hn : 3 ≤ n) :
    Angles.ratio (turn n) = (n:ℝ)/(n-2:ℝ) := by
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h : (0:ℝ) < n := by linarith
  rw [Angles.ratio,turn,show 1 - 2*π/(n:ℝ)/π = ((n:ℝ)-2)/n by field_simp,inv_div]

end CornerRate.Sector
end Polygon
