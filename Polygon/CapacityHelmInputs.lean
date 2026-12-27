import Polygon.CapacityHelmFamily

/-! The moving-domain assumptions can now be formulated using plain
continuity of the representatives and no Lipschitz hypothesis. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

namespace Corner
variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

structure ContinuousModes (F : Family A R P K) where
  u : ℕ → ℕ → Plane → ℝ
  v : ℕ → Plane → ℝ
  represents : ∀ k j, ScalarMode F k j (u k j)
  positive : ∀ k, ∀ p ∈ interior (F.outer k).pts, 0 < u k 0 p
  continuous : ∀ k j, ContinuousOn (u k j) (F.outer k).pts
  smooth : ∀ k j, ∀ p ∈ (F.outer k).pts,
    p ∉ (F.outer k).pts.extremePoints ℝ → ContDiffAt ℝ 2 (u k j) p
  away : ∀ j, ∀ r > 0, ∃ (c : ℝ) (L : ℝ≥0), 0 < c ∧
    ∀ k, ∀ p ∈ interior (F.outer k).pts, Away (F.outer k) r p →
      RegularChart (u k j) (u k 0) p c L
  limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0
  converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun k => u k j p) atTop (𝓝 (v j p))

def ContinuousModes.scalar (M : ContinuousModes F) (h : Approaches P R) : ScalarModes F :=
  ⟨M.u,M.v,M.represents,M.positive,
    fun j => F.continuous_modes h j (fun k => M.u k j) (fun k => M.represents k j)
      (fun k => M.continuous k j),
    M.smooth,M.away,M.limit_nonzero,M.converges⟩

end Corner

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def HelmInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      ∃ (M : Corner.ContinuousModes S.family) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
        (∀ j x, PlanarValue R x.val (M.v j) (M.v 0) (b j x)) ∧
        ∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q

theorem HelmInputs.continuous {hn : 3 ≤ n} {hR : Regular n R}
    (h : HelmInputs hn hR U g q) : ContinuousInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,M,b,hr,hb,hf⟩ := h K hp A T
  exact ⟨ψ,hψ,M.scalar ((U.close T.near_inner).subseq hψ),b,hr,hb,hf⟩

theorem HelmInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : HelmInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.continuous.hinge he hq

end Polygon.Capacity
