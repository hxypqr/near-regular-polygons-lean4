import Polygon.CapacityScalarInputs
import Polygon.CapacityExteriorLift

/-! Input from the exterior eigenfunction and its boundary values.
The trace extension and the gradient of the resulting lift are internal. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology ContDiff

attribute [local instance] separable

variable {A R : Body} [CompactSpace A.pts] {P K : ℕ → Body} {n : ℕ} {q : ℝ → ℝ}

def ExteriorEdge (hn : 3 ≤ n) (hR : Regular n R) (S : Family A R P K)
    (F : Frames n R K) (q : ℝ → ℝ) : Prop :=
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (X Z : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧
      Gradients (fun _ => 1) X Z (fun x => q (fold x)) a c ∧
      ∀ d ∈ Ioo (0:ℝ) ρ,
      let f := fun k => height (F.bodies i k)
      let E := fun k => (model A).e ∘ frame (F.c i k) (F.v i k)
      (∀ᶠ k in atTop, ∀ᵐ p ∂(volume.prod volume).restrict (Ioc a c ×ˢ Ioc (0:ℝ) d),
        ((S.spaces.pair k).outerMode 0).val (frame (F.c i k) (F.v i k) p) =
          X k p.1 p.2 • Side.turn (F.v i k) - Z k p.1 p.2 • F.v i k) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo a c →
        ∃ (t : C(A.pts,ℝ)) (u : ℕ → C(A.pts,ℝ)), Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (boundaryMap S.container y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          ExteriorLift S u f (F.c i) (F.v i) a c d ∧
          ∀ᶠ k in atTop, ∀ p ∈ Ioc a c ×ˢ Ioc 0 d, u k (E k p) = χ p.1



theorem ExteriorEdge.scalar {hn : 3 ≤ n} {hR : Regular n R} {S : Family A R P K} {F : Frames n R K}
    (h : ExteriorEdge hn hR S F q) : ScalarEdge hn hR S F q := by
  intro i a c ha hac hc
  obtain ⟨X,Z,ρ,hρ,hg,hm⟩ := h i a c ha hac hc
  refine ⟨X,Z,ρ,hρ,hg,?_⟩
  intro d hd
  obtain ⟨hν,ht⟩ := hm d hd
  refine ⟨hν,?_⟩
  intro χ hχ hs
  obtain ⟨t,u,hu,hb,hL,he⟩ := ht χ hχ hs
  exact ⟨t,u,hu,hb,ExteriorLift.scalar (F := F) (j := i) hL,he⟩

end Polygon.Capacity.Dirichlet

namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def ExteriorInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
      (f : ℕ → C(A.pts,ℝ)), let S := T.subseq hψ
      Rotates (eigen R) g (fun j a => f j (boundaryMap S.family.container a)) ∧
      Nonempty (Ratios S.family (model A) f) ∧
      (∃ F : Frames n R (K ∘ ψ), ExteriorEdge hn hR S.family F q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))


theorem ExteriorInputs.scalar {hn : 3 ≤ n} {hR : Regular n R}
    (h : ExteriorInputs hn hR U g q) : ScalarInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,f,hr,hm,⟨F,hF⟩,ha⟩ := h K hp A T
  exact ⟨ψ,hψ,f,hr,hm,⟨F,hF.scalar⟩,ha⟩

theorem ExteriorInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : ExteriorInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.scalar.hinge he hq

end Polygon.Capacity
