import Polygon.OrbitWordParamConeJetChart

/-! # All spatial orders of the strict vertex amplitude in the actual moving wall kernel -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}

def wallError (W : Slab) (i : Fin N) (A : ℕ → SceneDomain N → ℂ)
    (k : ℕ) (h p t : ℝ) (v : SceneDomain N) :=
  (phase (p/h*(cornerTime v.1 i v.2.1 v.2.2-t)))⁻¹ *
    wallKernel W i v.1 v.2.1 v.2.2 h p t -
    Slab.symbol (fun j => A j v) k (p/h)

lemma wallError_eq (W : Slab) (i : Fin N) (A : ℕ → SceneDomain N → ℂ)
    (k : ℕ) (h p t : ℝ) :
    wallError W i A k h p t = W.bareError (siteScene i) A k h p t := by
  funext v
  rw [wallError,bareError,siteScene_length,Temporal.bare_eq]
  rfl

def vertexLead (W : Slab) (i : Fin N) (v : SceneDomain N) :=
  (tipCoefficient i v.2.1 v.2.2 v.1 : ℂ) * W.windowWeight (cornerTime v.1 i v.2.1 v.2.2)

theorem wall_symbol (hn : 3 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts)
    (hl : ∀ b, Legal (readings i x y (0:space N) b).1) :
    let u : SceneDomain N := (0,x,y)
    let T := cornerTime (0:space N) i x y
    ∀ᶠ d in 𝓝 (0:ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-d < W.lo →
      ∃ A : ℕ → SceneDomain N → ℂ, A 0 = vertexLead W i ∧
        (∀ k v, v ∈ closedBall u ρ → ContDiffAt ℝ ∞ (A k) v) ∧
        ∀ k j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ h p t : ℝ, p/h ≠ 0 → ∀ v ∈ ball u ρ,
          ContDiffAt ℝ ∞ (wallError W i A k h p t) v ∧
          |p/h|^(k+1) * ‖iteratedFDeriv ℝ j (wallError W i A k h p t) v‖ ≤ M := by
  intro u T
  filter_upwards [siteScene_chart hn G hx hy hl] with d hd
  obtain ⟨ρ,V,hρ,hV,hs,hi,hp⟩ := hd
  refine ⟨ρ,hρ,fun W hw => ?_⟩
  obtain ⟨A,hA,ha,hB⟩ := bare_estimate hV hw (isCompact_closedBall ..) hs hi hp
  refine ⟨A,hA.trans (funext fun v => siteScene_front W v),ha,fun k j => ?_⟩
  obtain ⟨M,hM,hm⟩ := hB k j
  refine ⟨M,hM,fun h p t hq v hv => ?_⟩
  rw [wallError_eq]
  exact hm h p t hq v (interior_maximal ball_subset_closedBall isOpen_ball hv)

end Polygon.Transfer.NormalForm.Sectors
