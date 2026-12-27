import Polygon.OrbitRouteMovingTurn

/-! # Uniform rapid tails of a packet in physical coordinates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral Tail
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {h b : ℝ} {S : Set 𝓢(Plane,ℂ)}

theorem state_tail (hs : Bornology.IsVonNBounded ℂ S) (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, ∀ h ∈ Ioc (0:ℝ) 1, ∀ x ξ p : Plane,
      b*h^angleExponent m ≤ dist p x →
      ‖state g h x ξ p‖ ≤ C * h^q * weight (p-x) := by
  have hp : 0 < 1/2-angleExponent m := by
    have he := reserve_pos m
    unfold reserve at he
    linarith
  obtain ⟨d,_,hd⟩ := sufficient_order hp 0 (q+1/2)
  rw [add_zero] at hd
  obtain ⟨M,hM,hm⟩ := bounded_jets hs (d+4) 0
  refine ⟨M / b^d,by positivity,fun g hg h hh x ξ p he => ?_⟩
  let u := (√h)⁻¹ • (p-x)
  have h₀ := Real.sqrt_pos.mpr hh.1
  have h₁ : √h * ‖u‖ = ‖p-x‖ := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_inv_cancel_left₀ h₀.ne']
  have h₂ : ‖p-x‖ ≤ ‖u‖ := h₁.symm.le.trans
    (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hh.2))
  have h₃ := hm g hg u
  rw [norm_iteratedFDeriv_zero,pow_add,mul_assoc] at h₃
  rw [dist_eq_norm,←h₁] at he
  have h₄ := jet_gain hb hh.1 hh.2 hd (angular_far m hh.1 he) hM
    (show 0 ≤ (1+‖p-x‖)^4 * ‖g u‖ by positivity)
    ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by simp : ‖u‖ ≤ 1+‖u‖) d)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (add_le_add_right h₂ 1) 4) (norm_nonneg (g u))) (by positivity) (by positivity)).trans h₃)
  rw [Real.rpow_add hh.1,←Real.sqrt_eq_rpow,←mul_assoc] at h₄
  rw [le_weight_iff,state,norm_mul,norm_mul,norm_phase,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  rw [show (1+‖p-x‖)^4 * ((√h)⁻¹ * ‖g u‖) = ((1+‖p-x‖)^4 * ‖g u‖)/√h by ring]
  exact (div_le_iff₀ h₀).mpr h₄

lemma weight_two : MemLp weight 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm weight_int.1).mpr
  refine weight_int.mono' (by simp only [sq];exact weight_int.1.norm.mul weight_int.1.norm) ?_
  filter_upwards with x
  have hh : weight x ≤ 1 := by
    unfold weight
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (weight_nonneg x)]
  nlinarith [weight_nonneg x]

def weightCost := ‖weight_two.toLp weight‖

lemma lp_dominating {u : Ambient} {M : ℝ} (e : Plane ≃ᵢ Plane) (x : Plane)
    (he : ∀ᵐ p ∂volume, ‖u p‖ ≤ M * weight (e p - x)) : ‖u‖ ≤ M*weightCost := by
  let f := fun p => e p - x
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_sub_right volume x).comp (Region.preserving e)
  let v := weight_two.toLp weight
  change ‖u‖ ≤ M * ‖v‖
  rw [←Lp.norm_compMeasurePreserving v hf]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he,Lp.coeFn_compMeasurePreserving v hf,
    hf.quasiMeasurePreserving.ae weight_two.coeFn_toLp] with p hp h₁ h₂
  rw [h₁,Function.comp_apply,show v (f p) = weight (f p) from h₂,Real.norm_of_nonneg (weight_nonneg _)]
  exact hp

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

