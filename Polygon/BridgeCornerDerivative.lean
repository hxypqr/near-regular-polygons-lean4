import Polygon.CapacityBesselPair

/-! # Leading inward normal derivative on an actual sector side

A one-sided angular derivative identifies the trace of the Cartesian
gradient. The uniform remainder estimate for the rescaled expansion
then supplies its exact leading term at the vertex. -/

noncomputable section
namespace Polygon
namespace Capacity.Bessel.Chart
open Filter Topology Set Real Dirichlet

variable {S : Chart} {f : Plane → ℝ} {Λ r : ℝ}

def sideDerivative (S : Chart) (f : Plane → ℝ) (r : ℝ) : ℝ :=
  fderiv ℝ f (S.vertex + r • ray S.β) (tangent S.β)

lemma Classical.side_smooth (h : S.Classical f Λ) (hr : r ∈ Ioo 0 S.ρ) :
    ContDiffAt ℝ 2 f (S.vertex + r • ray S.β) := by
  have he := h.regular (r/S.ρ) ⟨div_pos hr.1 S.radius_pos,
    (div_lt_one S.radius_pos).mpr hr.2⟩ 0 (left_mem_Icc.mpr pi_pos.le)
  rwa [point,angle,zero_div,add_zero,mul_div_cancel₀ _ S.radius_pos.ne'] at he

lemma Classical.side_zero (h : S.Classical f Λ) (hr : r ∈ Ioo 0 S.ρ) :
    f (S.vertex + r • ray S.β) = 0 := by
  have he := h.left (r/S.ρ) ⟨(div_pos hr.1 S.radius_pos).le,
    ((div_lt_one S.radius_pos).mpr hr.2).le⟩
  rwa [point,angle,zero_div,add_zero,mul_div_cancel₀ _ S.radius_pos.ne'] at he

theorem Classical.side_formula (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1)
    (hr : r ∈ Ioo 0 (S.ρ/2)) :
    S.sideDerivative f r = r^(S.ν-1) * (S.ν * (h.sector h₀ h₁).expansion.value S.ρ r 0) := by
  let T := h.sector h₀ h₁
  let y (t : ℝ) := S.vertex + r • ray (S.β + t)
  have hs : r ∈ Ioo 0 S.ρ := ⟨hr.1,hr.2.trans (half_lt_self S.radius_pos)⟩
  have hy : HasDerivAt y (r • tangent S.β) 0 := by
    simpa [y] using! (((ray_deriv (S.β + 0)).scomp 0
      ((hasDerivAt_id' (0:ℝ)).const_add S.β)).const_smul r).const_add S.vertex
  have hf : DifferentiableAt ℝ f (y 0) := by
    simpa only [y,add_zero] using (h.side_smooth hs).differentiableAt (by norm_num)
  have hd := hf.hasFDerivAt.comp_hasDerivAt 0 hy
  rw [map_smul,smul_eq_mul] at hd
  obtain ⟨M,hM⟩ := T.uniform_bound
  have hw := T.expansion.wave_angle hM S.radius_pos hr.1 hr.2 0
  have he : r * S.sideDerivative f r = r * T.expansion.polar S.ρ r 0 1 := by
    have hy₀ : y 0 = S.vertex + r • ray S.β := by simp [y]
    rw [sideDerivative,← hy₀]
    apply tendsto_nhds_unique hd.tendsto_slope_zero_right
    apply hw.tendsto_slope_zero_right.congr'
    filter_upwards [Ioo_mem_nhdsGT T.width_pos] with t ht
    simp only [zero_add,Function.comp_apply,hy₀,h.side_zero hs]
    rw [← T.solution_eq S.radius_pos hr ht,h.solution h₀ h₁ _ _ (Ioo_subset_Icc_self ht)]
    simp [Expansion.wave,y]
  rw [mul_left_cancel₀ hr.1.ne' he]
  simp only [Expansion.polar,polarGradient,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  change r^(S.ν-1) * ((S.ν*T.expansion.value S.ρ r 0)*cos (S.ν*0) +
    (r*sin (S.ν*0))*T.expansion.gradient S.ρ r 0 1) = _
  simp [T]

theorem Classical.side_limit (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1) :
    Tendsto (fun r => S.sideDerivative f r / r^(S.ν-1)) (𝓝[>] (0:ℝ))
      (𝓝 (S.ν * S.amplitude f Λ)) := by
  let T := h.sector h₀ h₁
  obtain ⟨M,hM⟩ := T.uniform_bound
  have hv : Tendsto (fun r => T.expansion.value S.ρ r 0) (𝓝[>] (0:ℝ)) (𝓝 (T.expansion.coeff 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun r => Expansion.modulus S.ρ M * r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hI : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hI.const_mul (Expansion.modulus S.ρ M)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
    filter_upwards [Ioo_mem_nhdsGT (half_pos S.radius_pos)] with r hr
    rw [Real.norm_eq_abs]
    exact T.expansion.value_estimate hM S.radius_pos hr.1 hr.2 0
  rw [← h.leading_eq h₀ h₁,Dirichlet.leading_eq]
  apply (hv.const_mul S.ν).congr'
  filter_upwards [Ioo_mem_nhdsGT (half_pos S.radius_pos)] with r hr
  rw [h.side_formula h₀ h₁ hr,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr.1 _).ne']

end Capacity.Bessel.Chart
end Polygon
