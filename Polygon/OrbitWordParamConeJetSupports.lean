import Polygon.OrbitWordParamConeJetClosure

/-! # Smooth extensions on the entire compact moving support at a shielded visit -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}

variable {X Y : Set Plane} {V : Bool → Set Rays} {T d : ℝ} {W : Slab}

def wallReading (i : Fin N) (b : Bool) := signedReads b ∘ siteScene i

lemma wallReading_eq {u : SceneDomain N} (hu : Inside (siteScene i u)) (b : Bool) :
    wallReading i b u = readings i u.2.1 u.2.2 u.1 b := signedReads_eq hu b

theorem supportBox_legal (hn : 3 ≤ N) (hX : IsCompact X) (hY : IsCompact Y)
    (hv : ∀ b, StrictBand T d (V b))
    (he : ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ X, ∀ y ∈ Y,
      ∀ b, readings i x y z b ∈ V b) :
    ∃ a : ℝ, 0 < a ∧ (∀ b, MapsTo (wallReading i b) (closure (supportBox i X Y a)) (V b)) ∧
      ∀ b u, u ∈ closure (supportBox i X Y a) → ContDiffAt ℝ ∞ (wallReading i b) u := by
  obtain ⟨a,ha,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (he.and (siteScene_smooth hn i))
  have hsub : closure (supportBox i X Y a) ⊆ closedBall 0 a ×ˢ X ×ˢ Y :=
    closure_minimal inter_subset_left (isClosed_closedBall.prod (hX.isClosed.prod hY.isClosed))

  have hs (b : Bool) (u : SceneDomain N) (hu : u ∈ closure (supportBox i X Y a)) :
      ContDiffAt ℝ ∞ (wallReading i b) u := by
    obtain ⟨hz,hx,hy⟩ := hsub hu
    obtain ⟨hl,hr,hs⟩ := (hv false).valid _ ((h hz).1 u.2.1 hx u.2.2 hy false)
    have hc : ContDiffAt ℝ ∞ (siteScene i) u := (h hz).2 _ _
    obtain ⟨h₁,h₂⟩ := supportBox_polar hu hc.continuousAt hr hs
    exact (signedReads_smooth b h₁ h₂).comp u hc
  refine ⟨a,ha,fun b u hu => ?_,hs⟩
  refine closure_value hu (hs b u hu).continuousAt (hv b).compact.isClosed ?_
  intro v hv
  rw [wallReading_eq hv.2]
  exact (h hv.1.1).1 _ hv.1.2.1 _ hv.1.2.2 b

end Polygon.Transfer.NormalForm.Sectors
