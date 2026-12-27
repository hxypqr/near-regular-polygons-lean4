import Polygon.OrbitWordParamConeJetShift

/-! # Rapid spatial seminorm bounds for every earlier direct image -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open Hexagon.Packet.Front (tail)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {P : X → Rays}

namespace Jet

lemma Uniform.phase_mul {R : ℝ → X → ℂ} (hr : Uniform S R) (g : ℝ → ℝ) :
    Uniform S (fun q x => phase (g q) * R q x) := by
  refine ⟨fun q x hx => contDiffAt_const.mul (hr.smooth q x hx),fun j => ?_⟩
  obtain ⟨M,hM,hm⟩ := hr.bound j
  refine ⟨M,hM,fun q x hx => ?_⟩
  change ‖iteratedFDeriv ℝ j (phase (g q) • R q) x‖ ≤ M
  rw [iteratedFDeriv_const_smul_apply (contDiffAt_infty.mp (hr.smooth q x hx) j),
    norm_smul,norm_phase,one_mul]
  exact hm q x hx

lemma flat_expansion {F : X → ℝ → ℂ} (hd : 0 < d)
    (hf : ∀ w ∈ S ×ˢ Icc 0 d, ContDiffAt ℝ ∞ (Function.uncurry F) w)
    {x : X} (hx : x ∈ S) (hl : F x =ᶠ[𝓝 0] fun _ => 0) (he : F x =ᶠ[𝓝 d] fun _ => 0)
    {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    tail (F x) d q = (Complex.I/q)^(k+1) * rest F d k q x := by
  have h₀ (n : ℕ) : endpoint F n x = 0 := (time_end hl n).eq_of_nhds
  rw [expansion hd hf hx he hq k]
  simp only [tailSeries,h₀,mul_zero,Finset.sum_const_zero,zero_add]

end Jet

variable [FiniteDimensional ℝ X]

theorem StrictBand.spatial_direct (H : StrictBand T d U) (hw : T-d < W.lo)
    (hS : IsCompact S) (hp : MapsTo P S U) (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ P x) :
    ∃ R : ℕ → ℝ → X → ℂ, (∀ k, Jet.Uniform S (R k)) ∧
      ∀ k x, x ∈ S → ∀ h p t : ℝ, p/h ≠ 0 →
        W.reflected (P x) h p t = phase (p/h*((P x).2.1+(P x).2.2-t)) *
          ((Complex.I / ((p/h : ℝ):ℂ))^(k+1) * R k (p/h) x) := by
  obtain ⟨J,hJ⟩ := H.images
  obtain ⟨M,hM⟩ := H.compact.exists_bound_of_continuousOn
    (show Continuous (fun z : Rays => z.2.1+z.2.2) by fun_prop).continuousOn
  have hm (x : X) (hx : x ∈ S) : (P x).2.1+(P x).2.2 ≤ |M| :=
    (le_abs_self _).trans ((show |(P x).2.1+(P x).2.2| ≤ M from hM _ (hp hx)).trans
      (le_abs_self M))
  have hd : 0 < |M|+W.hi := by linarith [W.pos,W.ordered,abs_nonneg M]
  let G := fun x => Jet.slide W J |M| (P x)
  have hg (w) (hu : w ∈ S ×ˢ Icc 0 (|M|+W.hi)) :
      ContDiffAt ℝ ∞ (Function.uncurry G) w := by
    obtain ⟨hl,hr,hs'⟩ := H.valid _ (hp hu.1)
    exact (Jet.slide_smooth hl hr hs'
      (fun j h => (hJ _ (hp hu.1) j h).2.trans_lt hw) J |M| w.2).comp w
      (f:=fun z : X × ℝ => (P z.1,z.2))
      (((hs _ hu.1).comp w contDiffAt_fst).prodMk contDiffAt_snd)
  refine ⟨fun k q x => phase (-q*|M|) * Jet.rest G (|M|+W.hi) k q x,
    fun k => (Jet.uniform_rest hS hd hg k).phase_mul _,?_⟩
  intro k x hx h p t hq
  obtain ⟨hl,hr,hs'⟩ := H.valid _ (hp hx)
  obtain ⟨h₀,h₁⟩ := Jet.slide_zero hr hs' (hm _ hx) W J
  have hj (j) (hv : visible (P x) j) : j ∈ J ∧ distanceAt (P x) j < W.lo :=
    ⟨(hJ _ (hp hx) j hv).1,(hJ _ (hp hx) j hv).2.trans_lt hw⟩
  rw [Jet.shifted hl hr hs' hj (hm _ hx),Jet.flat_expansion hd hg hx h₀ h₁ hq k]
  ring

end Polygon.Transfer.NormalForm.Cone.Slab
