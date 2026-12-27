import Polygon.OrbitHexWaveSommerfeldMovingPhase

/-! Polynomial control of all orders of derivatives of the half-wave
factor in the moving Fourier variables. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


lemma curve_slice {p : Params} (hu : |p.2.1| * ‖u‖ < ‖p.1‖) :
    ContDiffAt ℝ ∞ (curve p) u :=
  (curve_smooth hu).comp u (contDiffAt_const.prodMk contDiffAt_id)

lemma drift_smooth (hu : |s| * ‖η‖ < ‖ξ‖) (t : ℝ) :
    ContDiffAt ℝ ∞ (drift ξ s t) η :=
  phase_smooth.contDiffAt.comp _ (curve_slice (p:=(ξ,s,t)) hu)

private lemma unit_estimate (hr : 0 < r) (R : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ bounded r R, ∀ u ∈ closedBall (0:Plane) 1,
      ∀ ρ : ℝ, 1 ≤ ρ →
        ‖iteratedFDeriv ℝ k (drift p.1 p.2.1 (p.2.2*ρ^2)) u‖ ≤ M*(ρ^2)^k := by
  obtain ⟨M,hM,hm⟩ := curve_bound hr R k
  have hm' := zero_lt_one.trans_le hM
  refine ⟨k.factorial * M^k,by positivity,fun p hp u hu ρ hρ => ?_⟩
  let V := {x : Plane | |p.2.1| * ‖x‖ < ‖p.1‖}
  have hv : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hx : u ∈ V := regular_of_mem hr hp hu
  have hf : ContDiffOn ℝ ∞ (curve p) V :=
    fun _ h => (curve_slice (p:=p) h).contDiffWithinAt
  have he : drift p.1 p.2.1 (p.2.2*ρ^2) = phase ∘ ((ρ^2) • curve p) := by
    funext x
    simp only [drift,curve,Function.comp_apply,Pi.smul_apply,smul_eq_mul]
    congr 1
    ring
  rw [he,←iteratedFDerivWithin_of_isOpen k hv hx]
  refine (norm_iteratedFDerivWithin_comp_le phase_smooth.contDiffOn
    (contDiffOn_const.smul hf) (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    uniqueDiffOn_univ hv.uniqueDiffOn (mapsTo_univ ..) hx
    (C:=1) (D:=ρ^2*M) ?_ ?_).trans (le_of_eq ?_)
  · intro l _
    rw [iteratedFDerivWithin_univ,phase_norm]
  · intro l hl hl'
    rw [iteratedFDerivWithin_of_isOpen l hv hx]
    change ‖iteratedFDeriv ℝ l (ρ^2 • curve p) u‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (a:=ρ^2)
      ((curve_slice (p:=p) hx).of_le (show (l:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)),
      norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hm p hp u hu l hl') (sq_nonneg ρ)).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hρ) hM) hl
  rw [mul_one,mul_pow]
  ring

theorem drift_bound (hr : 0 < r) (R : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : Plane, ‖ξ‖ ∈ Icc r R →
      ∀ t : ℝ, |t| ≤ R → ∀ s ∈ Ioo (0:ℝ) (r/4),
      ∀ η : Plane, s*‖η‖ ≤ r/4 →
        ‖iteratedFDeriv ℝ k (drift ξ s t) η‖ ≤ M*(1+‖η‖)^k := by
  obtain ⟨M,hM,hm⟩ := unit_estimate hr R k
  refine ⟨M,hM,fun ξ hξ t ht s hs η hη => ?_⟩
  let ρ := 1+‖η‖
  have hρ : 1 ≤ ρ := le_add_of_nonneg_right (norm_nonneg _)
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have h₀ := hs.1
  have hp : (ξ,s*ρ,t) ∈ bounded r R := by
    refine ⟨⟨mem_closedBall.mpr (by simpa using hξ.2),hξ.1⟩,
      ⟨by positivity,?_⟩,abs_le.mp ht⟩
    dsimp only [ρ]
    linarith [hs.2]
  have hu : ρ⁻¹ • η ∈ closedBall (0:Plane) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹),
      inv_mul_le_iff₀ hρ',mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have he := Annulus.norm_rescale hρ' (drift ξ s t) 0 (ρ⁻¹ • η) k
  simp only [zero_add,drift_scale,smul_inv_smul₀ hρ'.ne'] at he
  apply le_of_mul_le_mul_left _ (pow_pos hρ' k)
  rw [←he]
  refine (hm _ hp _ hu ρ hρ).trans (le_of_eq ?_)
  change M * (ρ^2)^k = ρ^k * (M * ρ^k)
  rw [sq,mul_pow]
  ring

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

