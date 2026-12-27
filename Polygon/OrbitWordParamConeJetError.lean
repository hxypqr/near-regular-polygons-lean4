import Polygon.OrbitWordParamConeJetPair

/-! # Spatial derivative estimates for the exact phase-removed error -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} {V : Bool → Set Rays} {P : Bool → X → Rays}

namespace Jet
variable {R : ℝ → X → ℂ}

def scaled (R : ℝ → X → ℂ) (k : ℕ) (q : ℝ) : X → ℂ :=
  (Complex.I/q)^(k+1) • R q

omit [FiniteDimensional ℝ X] in
lemma Uniform.scaled_smooth (hr : Uniform S R) (k : ℕ) (q : ℝ) {x : X} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (scaled R k q) x :=
  contDiffAt_const.smul (hr.smooth q x hx)

omit [FiniteDimensional ℝ X] in
lemma Uniform.scaled_bound (hr : Uniform S R) (k j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, ∀ x ∈ S,
      |q|^(k+1) * ‖iteratedFDeriv ℝ j (scaled R k q) x‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := hr.bound j
  refine ⟨M,hM,fun q x hx => ?_⟩
  by_cases hq : q = 0
  · simpa [hq] using hM
  rw [scaled,iteratedFDeriv_const_smul_apply (contDiffAt_infty.mp (hr.smooth q x hx) j),
    norm_smul,norm_pow,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    ← mul_assoc,← mul_pow,mul_one_div_cancel (abs_ne_zero.mpr hq),one_pow,one_mul]
  exact hm q x hx

end Jet

def spatialError (W : Slab) (P : Bool → X → Rays) (A : ℕ → X → ℂ)
    (k : ℕ) (h p t : ℝ) (x : X) :=
  (phase (p/h*(arrival P x-t)))⁻¹ * W.delayPair (fun b => P b x) h p t -
    symbol (fun i => A i x) k (p/h)

theorem strict_spatial_estimate (H : ∀ b, StrictBand T d (V b)) (W : Slab)
    (hS : IsCompact S) (hp : ∀ b, MapsTo (P b) S (V b))
    (hs : ∀ b x, x ∈ S → ContDiffAt ℝ ∞ (P b) x)
    (hr : ∀ x ∈ S, (P true x).2 = (P false x).2) :
    ∃ A : ℕ → X → ℂ, A 0 = W.initial ∘ P false - W.initial ∘ P true ∧
      (∀ i x, x ∈ S → ContDiffAt ℝ ∞ (A i) x) ∧
      ∀ k j : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ h p t : ℝ, p/h ≠ 0 → ∀ x ∈ interior S,
          ContDiffAt ℝ ∞ (W.spatialError P A k h p t) x ∧
          |p/h|^(k+1) * ‖iteratedFDeriv ℝ j (W.spatialError P A k h p t) x‖ ≤ M := by
  obtain ⟨A,R,hA,ha,hr',he⟩ := strict_spatial_pair H W hS hp hs hr
  refine ⟨A,hA,ha,fun k j => ?_⟩
  obtain ⟨M,hM,hm⟩ := (hr' k).scaled_bound k j
  refine ⟨M,hM,fun h p t hq x hx => ?_⟩
  have e : W.spatialError P A k h p t =ᶠ[𝓝 x] Jet.scaled (R k) k (p/h) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    rw [spatialError,he k y hy h p t hq,inv_mul_cancel_left₀
      (show phase (p/h*(arrival P y-t)) ≠ 0 from Complex.exp_ne_zero _),add_sub_cancel_left]
    rfl
  refine ⟨((hr' k).scaled_smooth k _ (interior_subset hx)).congr_of_eventuallyEq e,?_⟩
  rw [(e.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  exact hm _ _ (interior_subset hx)

end Polygon.Transfer.NormalForm.Cone.Slab
