import Polygon.OrbitHexWaveWeight

/-! An exponentially weighted energy estimate forces vanishing beyond
the level set reached in the elapsed time. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Capacity.Dirichlet Set
open scoped RealInnerProductSpace

variable {φ : Plane → ℝ} {a b c : ℝ} {v w : Sca}

lemma mass_upper (B : Multiplier (weight φ a)) (ha : 0 ≤ a)
    (hv : ∀ᵐ x ∂volume, b < φ x → v x = 0) :
    mass B v ≤ Real.exp (a*b) * ‖v‖^2 := by
  rw [mass_weight,← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae (weighted_integrable B v)
    ((L2.integrable_inner (𝕜:=ℝ) v v).const_mul _) ?_
  filter_upwards [hv] with x hx
  rw [Real.inner_apply,← sq]
  rcases le_or_gt (φ x) b with h|h
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h ha)) (sq_nonneg _)
  · simp [hx h]

lemma mass_lower (B : Multiplier (weight φ a)) (hφ : Continuous φ)
    (ha : 0 ≤ a) (w : Sca) (c : ℝ) :
    Real.exp (a*c) * (∫ x in {x | c < φ x}, (w x)^2) ≤ mass B w := by
  have hi : Integrable (fun x => (w x)^2) := by
    simpa only [Real.inner_apply,sq] using L2.integrable_inner (𝕜:=ℝ) w w
  rw [mass_weight,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:={x | c < φ x})
    (weighted_integrable B w) (Eventually.of_forall fun _ => by dsimp;positivity))
  refine integral_mono_ae (hi.integrableOn.const_mul _)
    (weighted_integrable B w).integrableOn ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hφ.measurable)] with x hx
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (show c < φ x from hx).le ha)) (sq_nonneg _)

lemma cut (hφ : Trials.Smooth φ)
    (h : ∀ a : ℝ, 0 ≤ a → ∀ B : Multiplier (weight φ a),
      mass B w ≤ Real.exp (a*b) * ‖v‖^2) (hc : b < c) :
    ∀ᵐ x ∂volume, c < φ x → w x = 0 := by
  have hi : Integrable (fun x => (w x)^2) := by
    simpa only [Real.inner_apply,sq] using L2.integrable_inner (𝕜:=ℝ) w w
  have he : (∫ x in {x | c < φ x}, (w x)^2) = 0 := by
    apply le_antisymm _ (integral_nonneg (fun _ => sq_nonneg _))
    have ht : Tendsto (fun a : ℝ => Real.exp (a*(b-c)) * ‖v‖^2) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hc))).mul_const (‖v‖^2)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    obtain ⟨B⟩ := multiplier (weight_smooth hφ a)
    have hu := (mass_lower B hφ.cd.continuous ha w c).trans (h a ha B)
    rw [mul_sub,Real.exp_sub,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact hu
  have hn : (fun x => (w x)^2) =ᵐ[volume.restrict {x | c < φ x}] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hi.integrableOn).mp he
  have hf := (ae_restrict_iff' (measurableSet_lt measurable_const hφ.cd.continuous.measurable)).mp hn
  filter_upwards [hf] with x hx hxc
  exact sq_eq_zero_iff.mp (hx hxc)

end Polygon.Hexagon.Packet.Energy
