import Polygon.OrbitWordParamConeJetBound

/-! # Smooth spatial lift of the actual averaged strict front and its time tail -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open Hexagon.Packet.Front (response tail)

theorem StrictBand.spatial_profile (H : StrictBand T d U) (W : Slab) :
    ∃ A : Rays → ℝ → ℂ,
      (∀ x ∈ U ×ˢ Icc 0 W.hi, ContDiffAt ℝ ∞ (Function.uncurry A) x) ∧
      (∀ z ∈ U, A z =ᶠ[𝓝 W.hi] fun _ => 0) ∧
      ∀ z ∈ U, ∀ h p t : ℝ, W.delay z h p t = phase (p/h*(z.2.1+z.2.2-t)) *
        (W.initial z + tail (A z) W.hi (p/h)) := by
  obtain ⟨A,hA,h₀,hD⟩ := H.profiles W
  let G := fun (w : Rays × ℝ) (v : ℝ) => A (w.1,v) w.2
  let F := fun z => blend (fun v => A (z,v))
  have he : Function.uncurry F = Jet.avg 0 1 G (fun v => (Front.weight v : ℂ)) := by
    funext w
    simp only [Function.uncurry,F,blend,Jet.avg,G,Complex.real_smul,smul_eq_mul]
  have hf (w) (hw : w ∈ U ×ˢ Icc 0 W.hi) :
      ContDiffAt ℝ ∞ (Function.uncurry F) w := by
    rw [he]
    refine Jet.avg_smooth ?_ Front.density.1.ofReal
    intro v hv
    exact (hA ((w.1,v),w.2) ⟨⟨hw.1,hv⟩,hw.2⟩).comp (w,v)
      (f:=fun z : (Rays × ℝ) × ℝ => ((z.1.1,z.2),z.1.2)) (by fun_prop)
  refine ⟨fun z => deriv (F z) * W.translate (z.2.1+z.2.2),?_,?_,?_⟩
  · intro w hw
    have hh := W.window_smooth
    have ht : ContDiff ℝ ∞
        (fun y : Rays × ℝ => W.windowWeight (y.1.2.1+y.1.2.2+y.2)) := by fun_prop
    exact (partial_smooth (hf w hw)).mul ht.contDiffAt

  · intro z hz
    obtain ⟨_,hr,hs⟩ := H.valid z hz
    filter_upwards [eventually_gt_nhds (show W.hi-(z.2.1+z.2.2) < W.hi by linarith)]
      with t ht
    have ht' : z.2.1+z.2.2+t ∉ Ioo W.lo W.hi := fun h => by linarith [h.2]
    simp only [Pi.mul_apply,translate,(W.window_outside ht').eq_of_nhds,mul_zero]
  intro z hz h p t
  obtain ⟨hl,hr,hs⟩ := H.valid _ hz
  have hv : ∀ u ∈ Icc 0 W.hi, ContDiffAt ℝ ∞ (F z) u := fun u hu =>
    (hf (z,u) ⟨hz,hu⟩).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have he₀ : F z 0 = π • baseValue z := by
    simp only [F,blend,h₀ z hz,integral_smul_const,Front.density.2]
  have hI : F z 0 * W.translate (z.2.1+z.2.2) 0 = W.initial z := by
    rw [he₀,initial,translate,add_zero,baseValue,←hl.value,Complex.ofReal_mul]
    simp only [Complex.real_smul]
    ring
  rw [hD z hz]
  change phase _ * response (F z) _ _ _ = _
  rw [translated_response (W.pos.trans_le W.ordered) hv (W.translate_smooth _)
    (W.translate_end (by positivity)),hI]

end Polygon.Transfer.NormalForm.Cone.Slab
