import Polygon.OrbitWordParamConeJetProfile

/-! # Smooth families with all spatial derivatives uniformly bounded -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open Hexagon.Packet.Front (tail)

namespace Jet
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {R Q : ℝ → X → ℂ}

structure Uniform (S : Set X) (R : ℝ → X → ℂ) : Prop where
  smooth : ∀ q : ℝ, ∀ x ∈ S, ContDiffAt ℝ ∞ (R q) x
  bound : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, ∀ x ∈ S,
    ‖iteratedFDeriv ℝ j (R q) x‖ ≤ M

lemma fixed (hs : IsCompact S) {F : X → ℂ} (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ F x) :
    Uniform S (fun _ => F) := by
  refine ⟨fun _ => hf,fun j => ?_⟩
  have hc : ContinuousOn (iteratedFDeriv ℝ j F) S := fun x hx =>
    ((hf x hx).continuousAt_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc
  exact ⟨max 0 M,by positivity,fun _ x hx => (hM x hx).trans (le_max_right ..)⟩

lemma Uniform.add (hr : Uniform S R) (hq : Uniform S Q) :
    Uniform S (fun q => R q + Q q) := by
  refine ⟨fun q x hx => (hr.smooth q x hx).add (hq.smooth q x hx),fun j => ?_⟩
  obtain ⟨A,hA,ha⟩ := hr.bound j
  obtain ⟨B,hB,hb⟩ := hq.bound j
  refine ⟨A+B,by positivity,fun q x hx => ?_⟩
  rw [iteratedFDeriv_add_apply (contDiffAt_infty.mp (hr.smooth q x hx) j)
    (contDiffAt_infty.mp (hq.smooth q x hx) j)]
  exact (norm_add_le ..).trans (add_le_add (ha q x hx) (hb q x hx))
lemma Uniform.sub (hr : Uniform S R) (hq : Uniform S Q) :
    Uniform S (fun q => R q - Q q) := by
  refine ⟨fun q x hx => (hr.smooth q x hx).sub (hq.smooth q x hx),fun j => ?_⟩
  obtain ⟨A,hA,ha⟩ := hr.bound j
  obtain ⟨B,hB,hb⟩ := hq.bound j
  refine ⟨A+B,by positivity,fun q x hx => ?_⟩
  rw [iteratedFDeriv_sub_apply (contDiffAt_infty.mp (hr.smooth q x hx) j)
    (contDiffAt_infty.mp (hq.smooth q x hx) j)]
  exact (norm_sub_le ..).trans (add_le_add (ha q x hx) (hb q x hx))

variable [FiniteDimensional ℝ X]

lemma wave (hs : IsCompact S) {F : X → ℝ → ℂ} (hd : 0 < d)
    (hf : ∀ w ∈ S ×ˢ Icc 0 d, ContDiffAt ℝ ∞ (Function.uncurry F) w) :
    Uniform S (fun q x => tail (F x) d q) := by
  let f := fun q t : ℝ => phase (q*t)
  have hi (q : ℝ) : IntegrableOn (f q) (Ioc (0:ℝ) d) :=
    ((show Continuous (f q) by unfold f phase;fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have he : (fun q x => tail (F x) d q) = fun q => avg 0 d F (f q) := by
    funext q x
    rw [tail,intervalIntegral.integral_of_le hd.le,avg]
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  rw [he]
  refine ⟨fun q x hx => avg_smooth (fun t ht => hf (x,t) ⟨hx,ht⟩) (hi q),fun j => ?_⟩
  obtain ⟨M,hM,hm⟩ := avg_bound hs hf j
  refine ⟨M*d,by positivity,fun q x hx => ?_⟩
  apply (hm x hx _ (hi q)).trans
  simp only [f,norm_phase,setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hd.le,smul_eq_mul,mul_one,le_refl]

end Jet

end Polygon.Transfer.NormalForm.Cone.Slab
