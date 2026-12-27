import Polygon.CapacityCornerFits

/-! The converse sector inclusion uses the strict inequalities for
the two incident planes. Thus every interior point close to a vertex
is represented by a positive radius and a strict angular coordinate. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Set Real Contact Tangential CornerRate
open scoped RealInnerProductSpace

lemma polar_half {a : ℝ} {x : Plane} (hx : face a x < 0) :
    0 < ‖x‖ ∧ ∃ t ∈ Ioo 0 π, x = ‖x‖ • Bessel.ray (a + π/2 + t) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr fun he => by simp [he] at hx
  let t := arccos (tangent a x / ‖x‖)
  have he := frame_norm a x
  have hw : |tangent a x| < ‖x‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 hr.le
    rw [sq_abs]
    linarith [sq_pos_of_ne_zero hx.ne]
  have hh := abs_lt.mp hw
  have h₁ : -1 < tangent a x / ‖x‖ := (lt_div_iff₀ hr).mpr (by linarith [hh.1])
  have h₂ : tangent a x / ‖x‖ < 1 := (div_lt_one hr).mpr hh.2
  have h₃ : t ∈ Ioo 0 π := ⟨arccos_pos.mpr h₂,arccos_lt_pi.mpr h₁⟩
  have hc : ‖x‖ * cos t = tangent a x := by
    rw [show cos t = _ from cos_arccos h₁.le h₂.le,mul_div_cancel₀ _ hr.ne']
  have hs : ‖x‖ * sin t = -face a x := by
    have hsin := sin_pos_of_pos_of_lt_pi h₃.1 h₃.2
    apply (sq_eq_sq₀ (mul_pos hr hsin).le (neg_nonneg.mpr hx.le)).mp
    have H := congrArg (fun y : ℝ => y^2) hc
    simp only [mul_pow] at H
    rw [mul_pow,neg_sq]
    linear_combination ‖x‖^2 * sin_sq_add_cos_sq t - H - he
  refine ⟨hr,t,h₃,?_⟩
  apply pair_injective (s := a) (t := a+π/2) (by simp)
  · rw [map_smul,smul_eq_mul,Model.ray_identity,eval,one_mul,
      show a-(a+π/2+t) = -(t+π/2) by ring,cos_neg,cos_add_pi_div_two,mul_neg,hs,neg_neg]
  · rw [map_smul,smul_eq_mul,Model.ray_identity,eval,one_mul,
      show a+π/2-(a+π/2+t) = -t by ring,cos_neg,hc]
    rfl

variable {n : ℕ} [NeZero n] {W V : Fin n → Plane} {B : Fin n → ℝ} {ρ : ℝ} {K : Body}

namespace Model
variable (M : Model K W B V ρ)

include M in
lemma interior_strict {x : Plane} (hx : x ∈ interior K.pts) (i : Fin n) :
    dot (W i) x < B i := by
  rw [M.region_eq] at hx
  have hm := interior_subset hx
  exact lt_of_le_of_ne (hm i) fun he => (on_boundary hm (M.unit i) he).2 hx

include M in
lemma polar {x : Plane} (hx : x ∈ interior K.pts) (i : Fin n) :
    0 < dist x (V i) ∧ ∃ t ∈ Ioo 0 (π / (M.chart i).ν), x = radial W V i (dist x (V i)) t := by
  let a := angle W (i-1) + gap W i
  have ha : face a (x - V i) < 0 := by
    rw [← ray_inner,← dot_eval,show ray 1 a = W i from
      (forward M.three W i).trans (M.normal_eq i).symm,map_sub,M.frame.start]
    exact sub_neg.mpr (M.interior_strict hx i)
  obtain ⟨hr,t,ht,he⟩ := polar_half ha
  rw [dist_eq_norm,M.chart_angle]
  have hy : x = radial W V i ‖x - V i‖ t := sub_eq_iff_eq_add'.mp he
  refine ⟨hr,t,⟨ht.1,?_⟩,hy⟩
  have hm := M.interior_strict hx (i-1)
  rw [hy,M.incoming] at hm
  have hs : 0 < sin (gap W i + t) := pos_of_mul_pos_right (by linarith : 0 < ‖x - V i‖ * sin (gap W i + t)) hr.le
  by_contra! hc
  have hd : sin (gap W i + t - π) ≥ 0 := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [ht.2,(M.valid i).2])
  rw [sin_sub_pi] at hd
  linarith

end Model
end Polygon.Capacity.Corner
