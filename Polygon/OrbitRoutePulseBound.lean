import Polygon.OrbitRoutePulseSmooth

/-! # One full power of uniform gain after removing the actual strict front -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Metric Hexagon.Packet
open scoped ContDiff
open Hexagon.Packet.Front (response tail)
variable {T d : ℝ} {U : Set Rays} {W : Slab}

def prompt (W : Slab) (z : Rays) (h p t : ℝ) : ℂ :=
  phase (p/h*(z.2.1+z.2.2-t)) *
    (((√(z.2.1*z.2.2))⁻¹ • (leading z.1 : ℂ)) * W.windowWeight (z.2.1+z.2.2))

lemma prompt_eq {z : Rays} (hl : Legal z.1) (h p t : ℝ) :
    W.prompt z h p t = phase (p/h*(z.2.1+z.2.2-t)) *
      (π • (baseValue z * W.translate (z.2.1+z.2.2) 0)) := by
  rw [prompt,translate,add_zero,baseValue,←hl.value,Complex.ofReal_mul]
  simp only [Complex.real_smul]
  ring

theorem StrictBand.bound (H : StrictBand T d U) (W : Slab) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
      |p/h| * ‖W.delay z h p t - W.prompt z h p t‖ ≤ C := by
  obtain ⟨A,hA,h₀,hD⟩ := H.profiles W
  let f := fun (w : Rays × ℝ) => deriv (A w) * W.translate (w.1.2.1+w.1.2.2)
  have hw := W.pos.trans_le W.ordered
  have hf : ∀ x ∈ (U ×ˢ Icc (0:ℝ) 1) ×ˢ Icc 0 W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry f) x := by
    intro x hx
    have hh := W.window_smooth
    have ht : ContDiff ℝ ∞
        (fun y : (Rays × ℝ) × ℝ => W.windowWeight (y.1.1.2.1+y.1.1.2.2+y.2)) := by fun_prop
    exact (partial_smooth (hA x hx)).mul ht.contDiffAt
  obtain ⟨C,hC,hB⟩ := uniform_tail hw (H.compact.prod isCompact_Icc) hf
  refine ⟨π*C,by positivity,fun z hz h p t => ?_⟩
  obtain ⟨hl,hr,hs⟩ := H.valid z hz
  rw [hD _ hz,prompt_eq hl,←mul_sub,norm_mul,norm_phase,one_mul]
  by_cases hq : p/h = 0
  · rw [hq,abs_zero,zero_mul]
    positivity
  have hq' := abs_pos.mpr hq
  have hc : ContinuousOn (Function.uncurry (fun v => A (z,v))) (Icc 0 1 ×ˢ Icc 0 W.hi) := by
    intro w hw'
    exact ((hA ((z,w.1),w.2) ⟨⟨hz,hw'.1⟩,hw'.2⟩).continuousAt.comp
      (f:=fun y : ℝ × ℝ => ((z,y.1),y.2)) (by fun_prop)).continuousWithinAt
  rw [mul_comm,←le_div_iff₀ hq',mul_div_assoc]
  apply translated_bound hw (W.translate_smooth _) hc
  intro v hv
  have ha (t : ℝ) (ht : t ∈ Icc 0 W.hi) : ContDiffAt ℝ ∞ (A (z,v)) t :=
    (hA ((z,v),t) ⟨⟨hz,hv⟩,ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)
  rw [translated_response hw ha (W.translate_smooth _) (W.translate_end (by positivity)),
    h₀ z hz,add_sub_cancel_left,le_div_iff₀ hq',mul_comm]
  exact hB (z,v) ⟨hz,hv⟩ (p/h)

theorem StrictBand.lagged (H : StrictBand T d U) (hw : T-d < W.lo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
      |p/h| * ‖W.lagged z h p t - W.prompt z h p t‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := H.rapid hw 1
  obtain ⟨B,hB,hb⟩ := H.bound W
  refine ⟨A+B,by positivity,fun z hz h p t => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (W.delay z h p t) _) (abs_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (by simpa only [pow_one] using ha z hz h p t) (hb z hz h p t)

end Polygon.Transfer.NormalForm.Cone.Slab
