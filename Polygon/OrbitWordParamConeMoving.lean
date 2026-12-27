import Polygon.OrbitWordParamConeMovingFront

/-! # Uniform cone responses for varying angular and radial data -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {u : Angle} {a b ε : ℝ}

def Gate.moving (g : Gate) (θ : Angle) (r s h p : ℝ) :=
  response (blend (fun v => sample (θ,(r,s),v))) g.d g.χ (p/h)

theorem Legal.uniform (hu : Legal u) (ha : 0 < a) (hε : 0 < ε) :
    ∃ (g : Gate) (M : ℝ), 0 ≤ M ∧ ∀ θ ∈ Metric.closedBall u g.d, Legal θ → ∀ r ∈ Set.Icc a b,
      ∀ s ∈ Set.Icc a b, ∀ h p, 0 < h → ε ≤ p →
      ‖g.moving θ r s h p - ↑(leading θ)‖ ≤ M*h := by
  obtain ⟨d,hd,F,hF⟩ := hu.tube (b:=b) ha
  obtain ⟨g,rfl⟩ := gate_exists hd
  let X := fun z => deriv (F z) * g.χ
  have hX : ∀ z ∈ Cone.tube u g.d a b ×ˢ Set.Icc 0 g.d, ContDiffAt ℝ ∞ (Function.uncurry X) z := by
    intro z hz
    exact (partial_smooth (hF z.1 hz.1 z.2 hz.2).2.2).mul
      (g.smooth.contDiffAt.comp z (f:=Prod.snd) contDiff_snd.contDiffAt)
  obtain ⟨B,hB,hbound⟩ := uniform_tail hd (compact_tube u g.d a b) hX

  refine ⟨g,π*(B/ε),by positivity,fun θ hθ hl r hr s hs h p hh hp => ?_⟩
  let Y := fun v => sample (θ,(r,s),v)
  have hm (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : (θ,(r,s),v) ∈ Cone.tube u g.d a b :=
    ⟨hθ,⟨hr,hs⟩,hv⟩
  have hc : ContinuousOn (Function.uncurry Y) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d) := by
    let ι := fun w : ℝ × ℝ => ((θ,(r,s),w.1),w.2)
    have hc : Continuous ι := by unfold ι; fun_prop
    have hc' : ContinuousOn (Function.uncurry F ∘ ι) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d) := by
      intro w hw
      exact (((hF _ (hm _ hw.1) _ hw.2).2.2.continuousAt).comp (f:=ι) hc.continuousAt).continuousWithinAt
    exact hc'.congr fun w hw => (hF _ (hm _ hw.1) _ hw.2).2.1.symm
  have heq : (↑(leading θ):ℂ) = π • (↑(kernel θ 0):ℂ) := by
    rw [Complex.real_smul,← Complex.ofReal_mul,hl.value]
  rw [heq,mul_assoc]
  apply blend_bound g hc
  intro v hv
  let z : Params := (θ,(r,s),v)
  have hz := hm v hv
  have haF (t : ℝ) (ht : t ∈ Set.Icc 0 g.d) := (hF z hz t ht).1
  have he : response (Y v) g.d g.χ (p/h) = response (F z) g.d g.χ (p/h) := by
    unfold response
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hd.le] at ht
    dsimp only
    rw [(hF z hz t ht).2.1]
  have hz' : F z 0 = ↑(kernel θ 0) := by
    rw [(hF z hz 0 ⟨le_rfl,hd.le⟩).2.1]
    simp [z,sample,Front.offset]
  rw [he,step_response hd haF g.smooth g.plateau.eq_of_nhds g.vanishes.eq_of_nhds,
    hz',add_sub_cancel_left]
  have ht := hbound z hz (p/h)
  rw [abs_of_pos (div_pos (hε.trans_le hp) hh),div_mul_eq_mul_div,div_le_iff₀ hh] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm]
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ht

theorem Legal.near (hu : Legal u) : ∀ᶠ θ in 𝓝 u, Legal θ := by
  have hp := hu.positive
  have ha : ContinuousAt A u := continuousAt_const.div continuousAt_fst hp.ne'
  have hb : ContinuousAt B u := (continuousAt_const.mul continuousAt_snd).div continuousAt_fst hp.ne'
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp),
    ((Real.continuous_cos.continuousAt.comp ha).sub (Real.continuous_cos.continuousAt.comp hb)).eventually (eventually_ne_nhds (sub_ne_zero.mpr hu.strict))]
    with θ hθ hh
  exact ⟨hθ,sub_ne_zero.mp hh⟩

theorem Legal.control (hu : Legal u) (ha : 0 < a) (hε : 0 < ε) :
    ∃ (g : Gate) (M : ℝ), 0 ≤ M ∧ ∀ᶠ θ in 𝓝 u, ∀ r ∈ Set.Icc a b,
      ∀ s ∈ Set.Icc a b, ∀ h p, 0 < h → ε ≤ p →
      ‖g.moving θ r s h p - ↑(leading u)‖ ≤ M * (h + dist θ u) := by
  obtain ⟨g,M,hM,he⟩ := hu.uniform (b:=b) ha hε
  obtain ⟨K,S,hS,hK⟩ := hu.smooth.exists_lipschitzOnWith
  refine ⟨g,M+K,by positivity,?_⟩
  filter_upwards [hu.near,hS,Metric.closedBall_mem_nhds u g.pos] with θ hl hs' ht r hr s hs h p hh hp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (↑(leading θ):ℂ) _).trans ?_
  rw [←Complex.ofReal_sub,Complex.norm_real,←dist_eq_norm (leading θ) (leading u)]
  refine (add_le_add (he θ ht hl r hr s hs h p hh hp) (hK.dist_le_mul _ hs' _ (mem_of_mem_nhds hS))).trans ?_
  nlinarith [mul_nonneg hM (dist_nonneg (x:=θ) (y:=u)),mul_nonneg K.coe_nonneg hh.le]

end Cone

end Polygon.Transfer.NormalForm
