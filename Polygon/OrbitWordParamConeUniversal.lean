import Polygon.OrbitWordParamConeWindowMeas

/-! # Polynomial cost for arbitrary companion slabs, including grazing configurations -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Sector CornerRate.Angle.Geometric CornerRate.Angle.Sommerfeld

lemma cost_mono (ha : 0 < a) (hab : a ≤ b) : cost 1 b ≤ cost 1 a := by
  have h : π/b ≤ π/a := div_le_div_of_nonneg_left pi_pos.le ha hab
  have hm : maxImages b ≤ maxImages a := by
    refine Finset.card_le_card (fun i hi => ?_)
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    have ht := mul_le_mul_of_nonneg_right h pi_pos.le
    exact Finset.mem_Icc.mpr ⟨le_trans (monotone_index (by linarith)) h₁,
      h₂.trans (monotone_index (by linarith))⟩
  unfold cost
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by simpa using hab))

namespace Slab
variable (W : Slab)

lemma weight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h p T : ℝ, ∀ t ∈ Ioc W.lo W.hi,
      ‖(W.test h p T).weight t‖ ≤ C*(1+|p/h|) * testing 1 t := by
  have ht : Continuous (testing 1) := by unfold testing;fun_prop
  have hp (t : ℝ) (h : t ∈ Icc W.lo W.hi) : 0 < testing 1 t := by
    have h' := W.pos.trans_le h.1
    unfold testing;positivity
  have hc : ContinuousOn (fun t => (‖deriv W.χ t‖+‖W.χ t‖) / testing 1 t) (Icc W.lo W.hi) :=
    ((W.smooth.continuous_deriv (by simp)).norm.add W.smooth.continuous.norm).continuousOn.div
      ht.continuousOn (fun t h => (hp t h).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 0 C,le_max_left _ _,fun h p T t ht => ?_⟩
  have hj := Ioc_subset_Icc_self ht
  have hb : (‖deriv W.χ t‖+‖W.χ t‖) ≤ max 0 C * testing 1 t := by
    rw [← div_le_iff₀ (hp _ hj)]
    exact (le_trans (le_abs_self _) (hC _ hj)).trans (le_max_right _ _)
  rw [Sector.Test.weight,norm_neg]
  change ‖deriv (fun x => W.χ x * Hexagon.Packet.phase (p/h*(x-T))) t‖ ≤ _
  rw [timed_derivative W.smooth]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Hexagon.Packet.norm_phase,mul_one,norm_mul,norm_mul,Hexagon.Packet.norm_phase,mul_one,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1+|p/h|))
  nlinarith [mul_nonneg (norm_nonneg (deriv W.χ t)) (abs_nonneg (p/h)),norm_nonneg (W.χ t)]

lemma universal {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Ioo (0:ℝ) π, a ≤ π-δ →
      ∀ (x y : Plane) (h p T : ℝ),
        ‖(W.test h p T).weakKernel δ x y‖ ≤ M*(1+|p/h|) := by
  obtain ⟨C,hC,hc⟩ := W.weight_bound
  have h₁ : 0 ≤ cost 1 a := by unfold cost;positivity
  refine ⟨C*(2*cost 1 a),by positivity,fun δ hd hδ x y h p T => ?_⟩
  let J := W.test h p T
  let F := fun t => testing 1 t * retardedPair δ x y t
  have hf : IntegrableOn F (Ioi (0:ℝ)) := Sector.Test.integrable hd x y
  let B := C*(1+|p/h|)
  have hB : 0 ≤ B := by unfold B;positivity
  have hi : IntegrableOn (fun t => B * |F t|) (Ioi (0:ℝ)) := hf.abs.const_mul B
  refine le_trans (norm_integral_le_of_norm_le (hi.mono_set J.subset) ?_) ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet J.span from measurableSet_Ioc)] with t ht
    have hp : 0 < t := J.subset ht
    change ‖J.weight t * (retardedPair δ x y t : ℂ)‖ ≤ B*|F t|
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold F
    rw [abs_mul,abs_of_pos (show 0 < testing 1 t by unfold testing;positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc _ _ _ t ht) (abs_nonneg _)
  refine (setIntegral_mono_set hi (ae_of_all _ fun t => mul_nonneg hB (abs_nonneg _))
    (Eventually.of_forall fun _ hx => J.subset hx)).trans ?_
  rw [integral_const_mul,mul_right_comm C (2*cost 1 a)]
  exact mul_le_mul_of_nonneg_left ((retarded_bound hd zero_lt_one x y).trans
    (mul_le_mul_of_nonneg_left (cost_mono ha hδ) (by norm_num))) hB

end Slab


end Polygon.Transfer.NormalForm.Cone
