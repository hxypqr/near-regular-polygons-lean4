import Polygon.CapacityCornerFits

/-! Uniform Lipschitz and lower estimates for the normalized ground
state on an actual circular arc. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Set Real Filter
open scoped Topology NNReal

variable {K : Body} {S : Bessel.Chart} {f : Plane → ℝ} {C : ℝ≥0} {δ : ℝ}

def arcBound (C : ℝ≥0) (ρ : ℝ) := (C * ρ / ρ^4 : ℝ).toNNReal

lemma angular (S : Bessel.Chart) : LipschitzWith S.ρ.toNNReal (S.point 1) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (S.point_dt 1 t).differentiableAt)
  intro t
  have ht : ‖Bessel.tangent (S.angle t)‖ = 1 := by
    have h : ‖Bessel.tangent (S.angle t)‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      simp [Bessel.tangent,Strict.axis]
    nlinarith [norm_nonneg (Bessel.tangent (S.angle t))]
  have hp := S.radius_pos
  have hν := zero_lt_one.trans_le S.low
  change ‖deriv (S.point 1) t‖ ≤ (S.ρ.toNNReal : ℝ)
  rw [(S.point_dt 1 t).deriv,norm_smul,ht,mul_one,mul_one,Real.coe_toNNReal _ hp.le,
    Real.norm_of_nonneg (div_nonneg hp.le hν.le)]
  exact div_le_self hp.le S.low

theorem Fits.angular_bound (H : Fits K S) (hr : S.ρ ≤ 1) (hf : LipschitzOnWith C f K.pts) :
    LipschitzOnWith (arcBound C S.ρ) (S.outer f) (Icc 0 π) := by
  have hp := S.radius_pos
  have h₀ : S.ρ^4 ≤ S.ρ^S.ν := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hp hr S.high
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hx (a : ℝ) (ha : a ∈ Icc 0 π) : S.point 1 a ∈ K.pts :=
    H.closed ⟨(1,a),⟨right_mem_Icc.mpr zero_le_one,ha⟩,rfl⟩
  have hu := (hf.dist_le_mul _ (hx _ hs) _ (hx _ ht)).trans
    (mul_le_mul_of_nonneg_left ((angular S).dist_le_mul s t) C.coe_nonneg)
  rw [Real.coe_toNNReal _ hp.le] at hu
  rw [arcBound,Real.coe_toNNReal _ (by positivity),Real.dist_eq,Bessel.Chart.outer,
    Bessel.Chart.outer,← sub_div,abs_div,abs_of_pos (Real.rpow_pos_of_pos hp S.ν),
    ← Real.dist_eq,div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) _ (by positivity) h₀
  rwa [mul_assoc]

theorem Fits.ground (H : Fits K S) (hr : S.ρ ≤ 1) (hf : LipschitzOnWith C f K.pts)
    (hn : ∀ p ∈ K.pts, 0 ≤ f p) (hm : δ ≤ f (S.point 1 (π/2))) :
    S.Ground f δ (arcBound C S.ρ) := by
  have h₀ := S.radius_pos
  have hz := zero_lt_one.trans_le S.low
  have hh (t : ℝ) (ht : t ∈ Icc 0 π) : 0 ≤ f (S.point 1 t) :=
    hn _ (H.closed ⟨(1,t),⟨right_mem_Icc.mpr zero_le_one,ht⟩,rfl⟩)
  refine ⟨H.angular_bound hr hf,hh,hm.trans ?_⟩
  rw [Bessel.Chart.outer,le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (hh _ ⟨(half_pos pi_pos).le,(half_lt_self pi_pos).le⟩)
    (Real.rpow_le_one h₀.le hr hz.le)

end Polygon.Capacity.Corner
