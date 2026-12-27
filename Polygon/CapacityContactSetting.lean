import Polygon.CapacityContactNear
import Polygon.CapacitySupported
import Polygon.CapacityRealInputs

/-! Extract a common ambient disk and construct both bases, the
ambient H¹₀ model and the zero-extension property on the resulting
subsequence. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Polygon.Contact Set Metric Filter Topology

variable {R : Body} {K P : ℕ → Body}

theorem extract_setting (hK : Approaches K R) (hP : Near (placed R P K) R)
    (he : ∀ i, (K i).pts ⊆ (P i).pts) :
    ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ) (A : Body) (_ : CompactSpace A.pts),
      Setting A R (P ∘ ψ) (K ∘ ψ) := by
  obtain ⟨M,hM⟩ := R.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hr : R.pts ⊆ closedBall (0 : Plane) (1+M) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (hM x hx).trans (le_add_of_nonneg_left zero_le_one)
  let A : Body := ⟨closedBall 0 (1+M),isCompact_closedBall _ _,convex_closedBall _ _,
      R.inside.mono (interior_mono hr)⟩
  obtain ⟨ψ,hψ,hp⟩ := extraction_of_frequently_atTop (hP.outside zero_lt_one).frequently
  refine ⟨ψ,hψ,A,isCompact_iff_compactSpace.mp A.compact,hr,?_,fun i => he (ψ i),
    (show Tendsto _ _ _ from hP).comp hψ.tendsto_atTop,hK.subseq hψ,supported hr⟩
  intro i x hx
  obtain ⟨y,hy,hy'⟩ := mem_thickening_iff.mp (hp i hx)
  apply mem_closedBall.mpr
  refine (dist_triangle x y 0).trans (add_le_add hy'.le ?_)
  rw [dist_zero_right]
  exact hM y hy

theorem contact_setting {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hR : Regular n R)
    (hK : Approaches K R) :
    ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ) (A : Body) (_ : CompactSpace A.pts),
      Setting A R (Q hn hR ∘ K ∘ ψ) (K ∘ ψ) :=
  extract_setting hK (contact_near hn hR hK) (fun i => Q_encloses hn hR (K i))

end Polygon.Capacity.Dirichlet


/-! The canonical enclosure admits a formulation in terms of the
remaining local asymptotics on registered domains. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology

attribute [local instance] Dirichlet.separable

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

theorem Dirichlet.Setting.subseq {A : Body} {P K : ℕ → Body} (S : Setting A R P K)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : Setting A R (P ∘ ψ) (K ∘ ψ) :=
  ⟨S.container,fun i => S.inside (ψ i),fun i => S.enclosing (ψ i),
    (show Tendsto _ _ _ from S.near_outer).comp hψ.tendsto_atTop,
    S.near_inner.subseq hψ,S.supported⟩

def LocalInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
      (f : ℕ → C(A.pts,ℝ)), let S := T.subseq hψ
      Rotates (eigen R) g (fun j a => f j (boundaryMap S.family.container a)) ∧
      Nonempty (Quotients S.family (model A) f) ∧
      (∃ F : Frames n R (K ∘ ψ), EdgeData hn hR S.family F q) ∧
      ArcData (U.Q ∘ K ∘ ψ) (K ∘ ψ) (fun i => (S.family.spaces.pair i).energy 0) ((n:ℝ)/(n-2:ℝ))

theorem LocalInputs.real [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : LocalInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) :
    RealInputs hn hR U g q := by
  intro K hK hp
  obtain ⟨φ,hφ,A,cA,T⟩ := contact_setting hn hR hK
  rw [← he] at T
  obtain ⟨ψ,hψ,f,hs⟩ := h (K ∘ φ) (fun i => hp (φ i)) A T
  exact ⟨φ ∘ ψ,hφ.comp hψ,A,cA,T.subseq hψ,f,hs⟩

end Polygon.Capacity
