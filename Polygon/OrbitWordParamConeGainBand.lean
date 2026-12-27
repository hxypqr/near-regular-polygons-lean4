import Polygon.OrbitWordParamConeEulerBand
import Polygon.OrbitHexWaveCosine

/-! # Fourier decay in the time mismatch of a frequency-tested planar pulse -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Spectral
variable (W : Slab) {C : Cutoff} {D : ℝ}


lemma frequency_slab (hc : Away C) :
    ∃ U : Slab, U.χ = (fun p => (C.chi 3 p : ℂ)) ∧
      Function.support U.χ ⊆ Ioc U.lo U.hi := by
  obtain ⟨d,hd,he⟩ := hc
  obtain ⟨b,hb⟩ := C.band.compact.isCompact.bddAbove
  let f := fun p => (C.chi 3 p : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (smooth_chi ⟨d,hd,he⟩)
  have hs (p : ℝ) (hp : f p ≠ 0) : d ≤ p ∧ p ≤ b := by
    have ht : C.band.weight p ≠ 0 := by
      intro ht
      simp [f,Cutoff.chi,ht] at hp
    exact ⟨he _ ht,hb (subset_tsupport _ ht)⟩
  obtain ⟨u,hu⟩ := C.band.nonzero
  have hdb := (he _ hu).trans (hb (subset_tsupport _ hu))
  have hl : f =ᶠ[𝓝 (d/2)] fun _ => 0 := by
    filter_upwards [eventually_lt_nhds (half_lt_self hd)] with p hp
    by_contra h
    exact hp.not_ge (hs p h).1
  have hr : f =ᶠ[𝓝 (b+1)] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds (lt_add_one b)] with p hp
    by_contra h
    exact hp.not_ge (hs p h).2
  refine ⟨⟨d/2,b+1,half_pos hd,by linarith,f,hf,hl,hr⟩,rfl,?_⟩
  exact fun p hp => ⟨(half_lt_self hd).trans_le (hs p hp).1,(hs p hp).2.trans (le_add_of_nonneg_right zero_le_one)⟩

end Slab


end Polygon.Transfer.NormalForm.Cone
