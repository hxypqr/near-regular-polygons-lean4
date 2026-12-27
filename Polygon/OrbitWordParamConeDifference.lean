import Polygon.OrbitWordParamConeFlat

/-! # Comparison of two time cutoffs on a common interval -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Hexagon.Packet.Front

variable {g : Gate}
lemma blend_difference {F : ℝ → ℝ → ℂ} {k : Gate} (hk : k.d = g.d)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 g.d))
    {q M : ℝ} (j : ℕ)
    (he : ∀ v ∈ Icc (0:ℝ) 1,
      |q|^j * ‖response (F v) g.d k.χ q - response (F v) g.d g.χ q‖ ≤ M) :
    |q|^j * ‖response (blend F) g.d k.χ q - response (blend F) g.d g.χ q‖ ≤ π*M := by
  obtain ⟨hi,hh⟩ := response_blend g hc q
  have hck : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 k.d) := hk.symm ▸ hc
  obtain ⟨hk₁,hk₂⟩ := response_blend k hck q
  rw [hk] at hk₁ hk₂
  have hw : Integrable Front.weight (volume.restrict (Ioc (0:ℝ) 1)) := Front.density.1
  rw [hh,hk₂,←Front.density.2,←integral_sub hk₁ hi,←integral_mul_const,
    ←Real.norm_of_nonneg (by positivity : 0 ≤ |q|^j),←norm_smul,←integral_smul]
  apply norm_integral_le_of_norm_le (hw.mul_const M)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hp : 0 ≤ Front.weight v := by unfold Front.weight; positivity
  rw [←smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg hp,
    Real.norm_of_nonneg (by positivity : 0 ≤ |q|^j),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he _ (Ioc_subset_Icc_self hv)) hp


lemma response_difference {F : ℝ → ℂ} {k : Gate} (hk : k.d = g.d)
    (hf : ∀ t ∈ Icc 0 g.d, AnalyticAt ℝ F t) (q : ℝ) :
    response F g.d k.χ q - response F g.d g.χ q =
      Flat.osc g.d (deriv F * (k.χ - g.χ)) q 0 := by
  have hv : ContinuousOn (deriv F) (uIcc 0 g.d) := by
    rw [uIcc_of_le g.pos.le]
    exact fun t ht => (hf _ ht).deriv.continuousAt.continuousWithinAt
  have hw : Continuous (fun t : ℝ => phase (q*t)) := by unfold phase;fun_prop
  have hzero : k.χ g.d = 0 := hk ▸ k.vanishes.eq_of_nhds
  rw [step_response g.pos hf k.smooth k.plateau.eq_of_nhds hzero,
    step_response g.pos hf g.smooth g.plateau.eq_of_nhds g.vanishes.eq_of_nhds,
    add_sub_add_left_eq_sub]
  unfold tail Flat.osc
  rw [←intervalIntegral.integral_sub (f:=fun t => (deriv F * k.χ) t * phase (q*t))
    (g:=fun t => (deriv F * g.χ) t * phase (q*t))
    ((hv.mul k.smooth.continuous.continuousOn).mul hw.continuousOn).intervalIntegrable
    ((hv.mul g.smooth.continuous.continuousOn).mul hw.continuousOn).intervalIntegrable]
  exact intervalIntegral.integral_congr fun t _ => by simp [mul_sub,sub_mul]

end Slab


end Polygon.Transfer.NormalForm.Cone
