import Polygon.OrbitWordParamConeJetLagged

/-! # Full spatial symbol of the true two-point bare aperture in a strict chart -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} {P : X → Scene} {V : Bool → Set Rays}

def opticalLength (z : Scene) := ‖z.2.1‖ + ‖z.2.2‖

def principalFront (W : Slab) (z : Scene) :=
  W.initial (reads false z) - W.initial (reads true z)

theorem bare_symbol (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    (hS : IsCompact S) (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ P x)
    (hi : ∀ x ∈ S, Inside (P x)) (hp : ∀ b, MapsTo (reads b ∘ P) S (V b)) :
    ∃ (A : ℕ → X → ℂ) (R : ℕ → ℝ → X → ℂ),
      A 0 = W.principalFront ∘ P ∧
      (∀ i x, x ∈ S → ContDiffAt ℝ ∞ (A i) x) ∧
      (∀ k, Jet.Uniform S (R k)) ∧
      ∀ k x, x ∈ S → ∀ h p t : ℝ, p/h ≠ 0 →
        Temporal.bare W (P x).1 (P x).2.1 (P x).2.2 h t p =
          phase (p/h*(opticalLength (P x)-t)) *
          (symbol (fun i => A i x) k (p/h) + (Complex.I / ((p/h : ℝ):ℂ))^(k+1) * R k (p/h) x) := by
  obtain ⟨A,R,hA,ha,hr,he⟩ := strict_retarded_pair H hw hS hp
    (fun b x hx => (reads_smooth b (hi x hx)).comp x (hs x hx)) (fun _ _ => rfl)
  refine ⟨A,R,hA,ha,hr,?_⟩
  intro k x hx h p t hq
  obtain ⟨hd,hx',hy'⟩ := hi x hx
  rw [Temporal.bare_eq,Sector.Test.weak_pair_split _ hd hx' hy']
  exact he k x hx h p t hq

def bareError (W : Slab) (P : X → Scene) (A : ℕ → X → ℂ)
    (k : ℕ) (h p t : ℝ) (x : X) :=
  (phase (p/h*(opticalLength (P x)-t)))⁻¹ *
    Temporal.bare W (P x).1 (P x).2.1 (P x).2.2 h t p -
    symbol (fun i => A i x) k (p/h)

theorem bare_estimate (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    (hS : IsCompact S) (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ P x)
    (hi : ∀ x ∈ S, Inside (P x)) (hp : ∀ b, MapsTo (reads b ∘ P) S (V b)) :
    ∃ A : ℕ → X → ℂ, A 0 = W.principalFront ∘ P ∧
      (∀ i x, x ∈ S → ContDiffAt ℝ ∞ (A i) x) ∧
      ∀ k j : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ h p t : ℝ, p/h ≠ 0 → ∀ x ∈ interior S,
          ContDiffAt ℝ ∞ (W.bareError P A k h p t) x ∧
          |p/h|^(k+1) * ‖iteratedFDeriv ℝ j (W.bareError P A k h p t) x‖ ≤ M := by
  obtain ⟨A,R,hA,ha,hr',he⟩ := bare_symbol H hw hS hs hi hp
  refine ⟨A,hA,ha,fun k j => ?_⟩
  obtain ⟨M,hM,hm⟩ := (hr' k).scaled_bound k j
  refine ⟨M,hM,fun h p t hq x hx => ?_⟩
  have e : W.bareError P A k h p t =ᶠ[𝓝 x] Jet.scaled (R k) k (p/h) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    rw [bareError,he k y hy h p t hq,inv_mul_cancel_left₀
      (show phase (p/h*(opticalLength (P y)-t)) ≠ 0 from Complex.exp_ne_zero _),add_sub_cancel_left]
    rfl
  refine ⟨((hr' k).scaled_smooth k _ (interior_subset hx)).congr_of_eventuallyEq e,?_⟩
  rw [(e.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  exact hm _ _ (interior_subset hx)

end Polygon.Transfer.NormalForm.Cone.Slab
