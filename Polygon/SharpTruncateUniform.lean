import Polygon.SharpTruncateUniformPower

/-! # Corner decay uniform in the mode and truncation scale -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open Set Corner

lemma far_scale {h r b ν : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hν : 0 ≤ ν) (hs : r ≤ 4*h) :
    b ≤ (4*h)^ν * (angularCost * (b / r^ν)) := by
  have he : b = r^ν * ((1:ℝ) * (b/r^ν)) := by
    rw [one_mul,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']
  exact he.trans_le (mul_le_mul (rpow_le_rpow hr.le hs hν)
    (mul_le_mul_of_nonneg_right angularCost_large (by positivity))
    (by positivity) (rpow_nonneg (hr.le.trans hs) _))

variable {n : ℕ} [NeZero n] {P : Body} {W V : Fin n → Plane} {B : Fin n → ℝ} {R : ℝ}
    (M : Model P W B V R) (D : Basis P P P)

include M in
theorem uniform_decay (i : Fin n) : UniformDecay D (V i) (exponent W i) := by
  intro t ht
  let a := min R 1
  have ha : 0 < a := lt_min M.radius zero_lt_one
  have hc := cost_pos (half_pos ht)
  obtain ⟨C,hC,hpow⟩ := uniform_power ha ht (M.high i)
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh j
  change 0 < h at hh
  have hΛ := eigen_pos P j
  let r := a/(1+eigen P j)
  obtain ⟨hr,hr',hl⟩ := uniform_radius ha (min_le_right R 1) hΛ
  let N := restrict_model M hr (hr'.trans (min_le_left R 1))
  let S := N.chart i
  have hν : 0 ≤ exponent W i := zero_le_one.trans (M.low i)
  obtain ⟨f,he,hb,hcl⟩ := smooth_sup D j (half_pos ht)
  have hv := Strict.vanish (pair_mem (mode D j))
  change ∀ᵐ x ∂volume, x ∉ interior P.pts → inclusion P (mode D j) x = 0 at hv
  rw [mode_scalar] at hv
  filter_upwards [he,hv] with x hx hz hi
  by_cases hu : x ∈ interior P.pts
  · rw [hx hu,Real.norm_eq_abs]
    refine le_trans ?_ (hpow _ _ hΛ hh)
    by_cases hs : r ≤ 4*h
    · exact (hb x (interior_subset hu)).trans (far_scale hr (by positivity) hν hs)
    obtain ⟨hd,θ,hθ,heq⟩ := N.polar hu i
    have hd' := mem_closedBall.mp hi
    have hsmall : dist x (V i) ∈ Ioo 0 (S.ρ/2) := by
      change dist x (V i) ∈ Ioo 0 (r/2)
      exact ⟨hd,by linarith⟩
    have hfit := N.fits i
    have hA := amplitude (hcl S hfit) hΛ.le hl
      (fun s hs' => hb _ (hfit.point (right_mem_Icc.mpr zero_le_one) hs')) hsmall hθ
    change x = S.vertex + dist x (V i) • Bessel.ray (S.β + θ) at heq
    rw [←heq] at hA
    have hzero := zero_le_one.trans angularCost_large
    exact hA.trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow hd.le (show dist x (V i) ≤ 4*h by linarith) hν)
      (mul_nonneg hzero (div_nonneg (by positivity) (rpow_nonneg hr.le _))))
  rw [hz hu,norm_zero]
  positivity

end Polygon.Sharp.Truncate

