import Polygon.OrbitHexWaveSommerfeldMaskCompressed
import Polygon.OrbitHexWaveSommerfeldMaskPinnedTest
import Polygon.OrbitHexWaveSommerfeldMaskAction

/-! Exact spatial actions at the two ends of a shielded passage,
with the output support projection retained. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter ContinuousLinearMap Real
open Transfer NormalForm.Cone NormalForm.Sectors NormalForm.Sectors.CutOrder
open scoped InnerProductSpace ComplexConjugate
variable {K : Body} {N : ℕ} {A : Layout N} {W : Slab} {C : Cutoff}
    {h t δ : ℝ} {T : Plane → Plane} {i j : Fin A.count} {L : Operators Ambient}
    {m u : FilterMask}

lemma real_reject_adjoint (hm : ∀ x, ∃ a : ℝ, m.f x = ↑a)
    (hu : ∀ x, ∃ a : ℝ, u.f x = ↑a) :
    adjoint (reject m u) = reject m u := by
  ext1 v
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [reject_ae m u v,reject_ae m u w] with x hv hw
  obtain ⟨a,ha⟩ := hm x
  obtain ⟨b,hb⟩ := hu x
  rw [hv,hw,outsideWeight,ha,hb,RCLike.inner_apply,RCLike.inner_apply]
  simp only [map_mul,map_sub,map_one,Complex.conj_ofReal]
  ring

theorem Acts.pinned_left
    (hA : Acts (Region.slabKernel K W C h t δ T m) (L*m.multiplier))
    (hp : ∃ J, L*m.multiplier = padded K J)
    (A : Layout N) (i : Fin A.count) (u : FilterMask) (v : Ambient) :
    ∀ᵐ x ∂volume, ((A.supportMask i).multiplier * L * reject m u) v x
      = (A.supports i ∩ interior K.pts).indicator
        (fun x => ∫ y in interior K.pts,
          Region.waveKernel W C h t δ T x y * reject m u v y) x := by
  let a := L * m.multiplier
  let d : Ambient := v-u.multiplier v
  have he : (A.supportMask i).multiplier * L * reject m u =
      (A.supportMask i).multiplier * (a*(1-u.multiplier)) := by
    simp only [a,reject,mul_assoc]
  rw [he]
  change ∀ᵐ x ∂volume, (A.supportMask i).clip (a d) x = _
  filter_upwards [(A.supportMask i).clip_ae (a d),hA.interior_input hp d] with x h₁ h₂
  change a d x = _ at h₂
  rw [h₁,h₂]
  by_cases hx : x ∈ A.supports i ∩ interior K.pts
  · have hs : (A.supportMask i).f x = 1 := by simp [Layout.supportMask,hx.1]
    rw [indicator_of_mem hx,hs,one_mul,
      ←integral_indicator isOpen_interior.measurableSet]
    apply integral_congr_ae
    filter_upwards [m.clip_ae d] with y hy
    change _ = (interior K.pts).indicator
      (fun y => Region.waveKernel W C h t δ T x y * m.clip d y) y
    by_cases hm : y ∈ interior K.pts <;>
      simp [inputInterior,Region.slabKernel,hm,hx.2,hy,mul_assoc]
  rw [indicator_of_notMem hx]
  by_cases hs : x ∈ A.supports i
  · have ht : x ∉ interior K.pts := fun h => hx ⟨hs,h⟩
    have he : Region.slabKernel K W C h t δ T m x = 0 := by
      funext y
      simp [Region.slabKernel,ht]
    simp [inputInterior,he]
  simp [Layout.supportMask,hs]

theorem Acts.pinned_right
    (hA : Acts (Region.slabKernel K W C h t δ T m) (L*m.multiplier))
    (hk : Controlled (Region.slabKernel K W C h t δ T m))
    (hp : ∃ J, L*m.multiplier = padded K J)
    {f : FilterMask} (hf : ∀ x, ∃ a : ℝ, f.f x = ↑a) (hu : ∀ x, ∃ a : ℝ, u.f x = ↑a)
    (v : Ambient) :
    ∀ᵐ y ∂volume, adjoint (reject f u * (L*m.multiplier)) v y =
      (tsupport m.f ∩ interior K.pts).indicator
        (fun y => conj (m.f y) * ∫ x in interior K.pts,
          conj (Region.waveKernel W C h t δ T x y) * reject f u v x) y := by
  change ∀ᵐ y ∂volume, adjoint ((reject f u).comp (L*m.multiplier)) v y = _
  rw [adjoint_comp,real_reject_adjoint hf hu]
  let d := reject f u v
  filter_upwards [hA.interior_adjoint hk hp d] with y hy
  change adjoint (L*m.multiplier) d y = _
  rw [hy]
  by_cases hm : y ∈ tsupport m.f ∩ interior K.pts
  · rw [indicator_of_mem hm,← integral_const_mul,←integral_indicator isOpen_interior.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ interior K.pts
    · simp only [Window.mirror,inputInterior,Region.slabKernel,indicator_of_mem hx,
        indicator_of_mem hm.2,map_mul,d]
      ring
    simp [Window.mirror,inputInterior,Region.slabKernel,hm.2,hx]
  rw [indicator_of_notMem hm]
  by_cases hs : y ∈ interior K.pts
  · have he := image_eq_zero_of_notMem_tsupport (f:=m.f) (x:=y) (fun h => hm ⟨h,hs⟩)
    simp [Window.mirror,inputInterior,Region.slabKernel,hs,he]
  simp [Window.mirror,inputInterior,hs]

end Polygon.Hexagon.Packet.Spectral.Window

