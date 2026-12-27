import Polygon.CapacityInteriorRatios
import Polygon.CapacityClassicalInputs
import Polygon.CapacityTraceAlong

/-! Only the interior mode values and their quotient gradients
are used on the moving domains. On the limiting polygon it suffices
to approach a boundary point by a single curve. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Clusters Metric
open scoped Topology

attribute [local instance] separable

variable {A R : Body} [CompactSpace A.pts] {P K : ℕ → Body} {F : Family A R P K}
    {g : ℕ → Boundary R → ℝ}

theorem Along.identify {p : Boundary R} {u v : Plane → ℝ} {b : ℝ}
    (h : Along R p.val u v b) {D : Factory A} {f : C(A.pts,ℝ)}
    (hi : R.pts ⊆ A.pts) (he : ∀ x ∈ interior R.pts, f (D.e x) = u x / v x) :
    f (boundaryMap hi p) = b := by
  obtain ⟨z,hz,hz',hb⟩ := h
  have ht : Tendsto (fun t => D.e (z t)) (𝓝[>] 0) (𝓝 (boundaryMap hi p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hz',Metric.tendsto_nhds.mp hz ε hε] with t h₁ h₂
    have hx := hi (interior_subset h₁)
    rw [show D.e (z t) = ⟨z t,hx⟩ from D.fixed ⟨z t,hx⟩]
    exact h₂
  apply tendsto_nhds_unique_of_eventuallyEq ((f.continuous.tendsto _).comp ht) hb
  exact hz'.mono fun t h => he _ h

def InteriorData (F : Family A R P K) (g : ℕ → Boundary R → ℝ) : Prop :=
  ∃ (M : InteriorModes F) (b : ℕ → Boundary R → ℝ),
    Rotates (eigen R) g b ∧ ∀ j x, Along R x.val (M.v j) (M.v 0) (b j x)

theorem InteriorData.ratios (h : InteriorData F g) (D : Factory A) :
    ∃ f : ℕ → C(A.pts,ℝ),
      Rotates (eigen R) g (fun j a => f j (boundaryMap F.container a)) ∧
      Nonempty (Ratios F D f) := by
  obtain ⟨M,b,hr,hb⟩ := h
  obtain ⟨f,hf,he⟩ := M.ratios D
  have heq : (fun j a => f j (boundaryMap F.container a)) = b := by
    funext j x
    exact (hb j x).identify (D := D) (f := f j) F.container (he j)
  exact ⟨f,by rw [heq]; exact hr,hf⟩

end Polygon.Capacity.Dirichlet


namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def InteriorInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      InteriorData S.family g ∧
      (∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))


theorem InteriorInputs.classical {hn : 3 ≤ n} {hR : Regular n R}
    (h : InteriorInputs hn hR U g q) : ClassicalInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,hi,hf,ha⟩ := h K hp A T
  obtain ⟨f,hr,hm⟩ := hi.ratios (model A)
  exact ⟨ψ,hψ,f,hr,hm,hf,ha⟩

theorem InteriorInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : InteriorInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.classical.hinge he hq

end Polygon.Capacity
