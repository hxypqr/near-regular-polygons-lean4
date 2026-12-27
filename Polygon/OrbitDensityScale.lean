import Polygon.OrbitDensitySeed

/-! # Localization before the mesh, motion and frequency cutoffs -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
open Metric Coherent.Moving
variable {e : Fin (S.degree+1) → Fin N} {X : Fin (S.degree+1) → Plane}
    {l : Fin (S.degree+1) → Beam.Image}

namespace Seed
variable (I : Seed P S e X l)

def frameMap := Longitudinal.frame X I.G.entering I.located.unit

def compactSet : Set (Variables S.degree) :=
  let H := I.joined.stationary_all I.located hn I.corner
    (p:=(1:Samples S.degree)) (fun _ => zero_lt_one)
  H.choose_spec.choose_spec.2.2.choose

def safe (v : CycleSpace S.degree) :=
  I.frameMap.symm v ∈ I.compactSet ∧ I.G.Spaced (I.frameMap.symm v).1.1 ∧
    (∀ i ∈ I.G.cuts, v.1 (previous i) ∈ interior R.pts ∧ v.1 i ∈ interior R.pts) ∧
    (∀ i, 0 < v.2 i) ∧ ∀ i ∈ I.G.cutsᶜ,
      P.t/2 < trail (e i) 0 (v.1 (previous i)) (v.1 i) (l i).1 (l i).2

lemma safe_iff (hw : Y.A.edge ∘ w = e) (x : space N) (v : CycleSpace S.degree) :
    I.safe v ↔ (I.atWord hw).Good ((I.atWord hw).boxFor x) v := by
  subst e
  rfl

set_option maxHeartbeats 1500000 in
theorem uniform :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (Y : Mesh P) (w : Y.SlotWord S) (hw : Y.A.edge ∘ w = e)
      (x : space N), ∀ v ∈ closedBall (X,(1:Samples S.degree)) (2*δ),
        ∀ᶠ y in 𝓝 v, (I.atWord hw).Good ((I.atWord hw).boxFor x) y := by
  by_cases hh : ∃ (Y : Mesh P) (w : Y.SlotWord S), Y.A.edge ∘ w = e
  · obtain ⟨Y,w,hw⟩ := hh
    obtain ⟨ε,hε,hu⟩ := (I.atWord hw).good_scale (I.room_at hw)
    filter_upwards [(eventually_lt_nhds (half_pos hε)).filter_mono nhdsWithin_le_nhds]
      with δ hδ Z a ha x v hv
    have hv' : v ∈ closedBall (X,(1:Samples S.degree)) ε :=
      closedBall_subset_closedBall (by linarith : 2*δ ≤ ε) hv
    filter_upwards [hu 0 v hv'] with y hy
    exact (I.safe_iff ha x y).mp ((I.safe_iff hw 0 y).mpr hy)
  exact Eventually.of_forall fun _ Y w hw => (hh ⟨Y,w,hw⟩).elim

end Seed
end Mesh
end Polygon.Transfer.NormalForm.Sectors
