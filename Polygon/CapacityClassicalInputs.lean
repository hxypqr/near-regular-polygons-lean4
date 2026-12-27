import Polygon.CapacityExteriorInputs
import Polygon.CapacityClassicalField

/-! The side data are ordinary functions and partial derivatives
of a Lipschitz representative of the outer ground state. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology ContDiff NNReal

attribute [local instance] separable

variable {A R : Body} [CompactSpace A.pts] {P K : ℕ → Body} {n : ℕ} {q : ℝ → ℝ}

def ClassicalPatch (S : Family A R P K) (G : ℕ → Plane → ℝ) (u : ℕ → C(A.pts,ℝ)) (f : ℕ → ℝ → ℝ)
    (c v : ℕ → Plane) (a b h : ℝ) : Prop :=
  ∃ r d L : ℝ, 0 < r ∧ r < edge ∧ 0 < d ∧ d ≤ L ∧ ∀ᶠ i in atTop,
    let I := aligned (K i) R
    ∃ (U : ℝ → ℝ → ℝ) (η : Plane → ℝ),
      Reflected U r d L ∧ Trials.Smooth η ∧
      (∀ p ∈ A.pts, η p = (u i ((model A).e p))^2) ∧
      (∀ p ∈ I.pts, |η p| ≤ L ∧ ‖Strict.grad η p‖ ≤ L) ∧
      (∀ p ∈ interior (S.outer i).pts, p ∉ I.pts → p ∉ cut (c i) (v i) I a b h →
        u i ((model A).e p) = 0) ∧
      (∀ y, frame (c i) (v i) y ∈ interior I.pts →
        frame (c i) (v i) y ∈ tsupport η → y ∈ box r d) ∧
      ∀ p ∈ frontier I.pts, η p ≠ 0 →
        let x := axialCoord (c i) (v i) p
        x ∈ Metric.ball edge r ∧ G i p = U x (f i x)

def Ground (S : Family A R P K) (G : ℕ → Plane → ℝ) : Prop :=
  ∀ᶠ i in atTop, (∃ C, LipschitzWith C (G i)) ∧
    (∀ᵐ p ∂volume, G i p = inclusion A ((S.spaces.pair i).outerMode 0) p)

theorem ClassicalPatch.exterior {S : Family A R P K} {u : ℕ → C(A.pts,ℝ)}
    {G : ℕ → Plane → ℝ} {c v : ℕ → Plane} {f : ℕ → ℝ → ℝ} {a b h : ℝ}
    (H : ClassicalPatch S G u f c v a b h) (hg : Ground S G) :
    ExteriorLift S u f c v a b h := by
  obtain ⟨r,d,L,hr,hre,hd,hL,hl⟩ := H
  refine ⟨r,d,L,hr,hre,hd,hL,?_⟩
  filter_upwards [hl,hg] with i hi hg'
  obtain ⟨U,η,hU,hη,he,hb,hs,hcut,hmatch⟩ := hi
  obtain ⟨⟨C,hC⟩,hm⟩ := hg'
  exact ⟨U,η,G i,C,hU,hη,he,hb,hs,hm,hC,zero_outside hC hm,hcut,hmatch⟩

def ClassicalEdge (hn : 3 ≤ n) (hR : Regular n R) (S : Family A R P K)
    (F : Frames n R K) (q : ℝ → ℝ) : Prop :=
  ∃ G, Ground S G ∧ ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (X Z : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧
      Gradients (fun _ => 1) X Z (fun x => q (fold x)) a c ∧
      ∀ d ∈ Ioo (0:ℝ) ρ,
      let f := fun k => height (F.bodies i k)
      let E := fun k => (model A).e ∘ frame (F.c i k) (F.v i k)
      (∀ᶠ k in atTop, ∀ p ∈ Ioc a c ×ˢ Ioc (0:ℝ) d,
        deriv (fun t => G k (frame (F.c i k) (F.v i k) (t,p.2))) p.1 = X k p.1 p.2 ∧
        deriv (fun t => G k (frame (F.c i k) (F.v i k) (p.1,t))) p.2 = Z k p.1 p.2) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo a c →
        ∃ (t : C(A.pts,ℝ)) (u : ℕ → C(A.pts,ℝ)), Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (boundaryMap S.container y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          ClassicalPatch S G u f (F.c i) (F.v i) a c d ∧
          ∀ᶠ k in atTop, ∀ p ∈ Ioc a c ×ˢ Ioc 0 d, u k (E k p) = χ p.1



theorem ClassicalEdge.exterior {hn : 3 ≤ n} {hR : Regular n R} {S : Family A R P K}
    {F : Frames n R K} (h : ClassicalEdge hn hR S F q) : ExteriorEdge hn hR S F q := by
  obtain ⟨G,hg,hh⟩ := h
  intro i a c ha hac hc
  obtain ⟨X,Z,ρ,hρ,hf,hm⟩ := hh i a c ha hac hc
  refine ⟨X,Z,ρ,hρ,hf,?_⟩
  intro d hd
  obtain ⟨hν,ht⟩ := hm d hd
  refine ⟨?_,?_⟩
  · filter_upwards [hν,hg,F.support i] with k hk hG hv
    obtain ⟨⟨C,hC⟩,hw⟩ := hG
    filter_upwards [classical_field (c := F.c i k) hv.2.1 hC hw
      (Ioc a c ×ˢ Ioc (0:ℝ) d),ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)]
      with p hp h
    rw [hp,(hk _ h).1,(hk _ h).2]
  intro χ hχ hs
  obtain ⟨t,u,hu,hb,hL,he⟩ := ht χ hχ hs
  exact ⟨t,u,hu,hb,hL.exterior hg,he⟩

end Polygon.Capacity.Dirichlet

namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def ClassicalInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
      (f : ℕ → C(A.pts,ℝ)), let S := T.subseq hψ
      Rotates (eigen R) g (fun j a => f j (boundaryMap S.family.container a)) ∧
      Nonempty (Ratios S.family (model A) f) ∧
      (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))


theorem ClassicalInputs.exterior {hn : 3 ≤ n} {hR : Regular n R}
    (h : ClassicalInputs hn hR U g q) : ExteriorInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,f,hr,hm,⟨F,hF⟩,ha⟩ := h K hp A T
  exact ⟨ψ,hψ,f,hr,hm,⟨F,hF.exterior⟩,ha⟩

theorem ClassicalInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : ClassicalInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.exterior.hinge he hq

end Polygon.Capacity
