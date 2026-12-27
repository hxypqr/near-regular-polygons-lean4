import Polygon.CapacityCornerCartesianInputs
import Polygon.CapacityCornerTrace

/-! Cartesian representatives with uniform regularity need no
extra hypotheses on their traces or their extensions to the plane. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark Dirichlet
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

namespace Corner
variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

structure ScalarModes (F : Family A R P K) where
  u : ℕ → ℕ → Plane → ℝ
  v : ℕ → Plane → ℝ
  represents : ∀ k j, ScalarMode F k j (u k j)
  positive : ∀ k, ∀ p ∈ interior (F.outer k).pts, 0 < u k 0 p
  lip : ∀ j, ∃ C : ℝ≥0, ∀ k, LipschitzOnWith C (u k j) (F.outer k).pts
  smooth : ∀ k j, ∀ p ∈ (F.outer k).pts,
    p ∉ (F.outer k).pts.extremePoints ℝ → ContDiffAt ℝ 2 (u k j) p
  away : ∀ j, ∀ r > 0, ∃ (c : ℝ) (L : ℝ≥0), 0 < c ∧
    ∀ k, ∀ p ∈ interior (F.outer k).pts, Away (F.outer k) r p →
      RegularChart (u k j) (u k 0) p c L
  limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0
  converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun k => u k j p) atTop (𝓝 (v j p))

theorem ScalarModes.extend (M : ScalarModes F) (k j : ℕ) :
    ∃ G : Plane → ℝ, Continuous G ∧ ∀ᵐ p ∂volume,
      G p = inclusion A ((F.spaces.pair k).outerMode j) p := by
  obtain ⟨C,hC⟩ := M.lip j
  let W := F.spaces.pair k
  have hw : W.outerMode j ∈ W.Q := W.Q.smul_mem _ (W.q_mem _)
  have hh : (inclusion A (W.outerMode j),(W.outerMode j).val) ∈ Strict.H0 (F.outer k) := hw
  exact Strict.continuous_extension hh (hC k).continuousOn (M.represents k j)

def ScalarModes.cartesian (M : ScalarModes F) : Modes F :=
  ⟨M.u,M.v,M.represents,M.positive,M.lip,M.smooth,M.extend,M.away,M.limit_nonzero,M.converges⟩

end Corner

variable {R : Body} {q : ℝ → ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ}

def ContinuousInputs (hn : 3 ≤ n) (hR : Regular n R) (U : Atlas n R E)
    (g : ℕ → Boundary R → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ K : ℕ → Body, (∀ i, 0 < loss U.Q (K i)) →
    ∀ (A : Body) [CompactSpace A.pts]
      (T : Setting A R (U.Q ∘ K) K), ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      let S := T.subseq hψ
      ∃ (M : Corner.ScalarModes S.family) (b : ℕ → Boundary R → ℝ), Rotates (eigen R) g b ∧
        (∀ j x, PlanarValue R x.val (M.v j) (M.v 0) (b j x)) ∧
        ∃ F : Frames n R (K ∘ ψ), ClassicalEdge hn hR S.family F q

theorem ContinuousInputs.cartesian {hn : 3 ≤ n} {hR : Regular n R}
    (h : ContinuousInputs hn hR U g q) : CartesianInputs hn hR U g q := by
  intro K hp A cA T
  obtain ⟨ψ,hψ,M,b,hr,hb,hf⟩ := h K hp A T
  exact ⟨ψ,hψ,M.cartesian,b,hr,hb,hf⟩

theorem ContinuousInputs.bessel [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : ContinuousInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) :
    BesselInputs hn hR U g q := h.cartesian.bessel he

theorem ContinuousInputs.hinge [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
    (h : ContinuousInputs hn hR U g q) (he : U.Q = Contact.Q hn hR) (hq : Hinge.Weight q) :
    PDEInputs U g (HingeCut (fun p => radial n p.val) q) :=
  h.cartesian.hinge he hq

end Polygon.Capacity
