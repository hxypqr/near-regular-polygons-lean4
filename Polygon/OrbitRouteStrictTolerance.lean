import Polygon.OrbitRouteStrictReady
import Polygon.OrbitSpatialPlaced

/-! # Simultaneous strict tolerances chosen before the mesh and the apertures -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window CornerPlan
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L} {ρ σ : Accuracy P}

def StrictTolerance (P : Subdivision hn hR L) (r : ℝ) (ρ : Accuracy P) :=
  ∀ S e X, Reference P r S e X → ∀ d ∈ Ioc 0 (ρ S e X),
    ∀ i, cornerTime 0 (e i) (X (previous i)) (X i) = elapsed P S i →
      Strict e X i → (beams e (elapsed P S) X i).StrictReady d

theorem strict_tolerance (P : Subdivision hn hR L) (hr : 0 < r) (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P r S e X → 0 < ρ S e X) :
    ∃ τ : Accuracy P, (∀ S e X, Reference P r S e X →
      0 < τ S e X ∧ τ S e X < ρ S e X) ∧ StrictTolerance P r τ := by
  have hh (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin N)
      (X : Fin (S.degree+1) → Plane) :
      ∃ a : ℝ, Reference P r S e X → (0 < a ∧ a < ρ S e X) ∧
        ∀ d ∈ Ioc 0 a, ∀ i, cornerTime 0 (e i) (X (previous i)) (X i) = elapsed P S i →
          Strict e X i → (beams e (elapsed P S) X i).StrictReady d := by
    by_cases h : Reference P r S e X
    · have ht (j : Fin (S.degree+1)) (v : Fin N) : X j ≠ point v 0 :=
        dist_pos.mp ((half_pos hr).trans_le ((h.1 j).2 v))
      have hu : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i,
          cornerTime 0 (e i) (X (previous i)) (X i) = elapsed P S i →
            Strict e X i → (beams e (elapsed P S) X i).StrictReady d := by
        refine eventually_all.mpr fun i => ?_
        by_cases ha : cornerTime 0 (e i) (X (previous i)) (X i) = elapsed P S i
        · by_cases hb : Strict e X i
          · filter_upwards [Beam.strict_ready (L:=beams e (elapsed P S) X i) hn
              (ht _ _) (ht _ _) ha hb] with d hd _ _ using hd
          exact Eventually.of_forall fun _ _ he => (hb he).elim
        exact Eventually.of_forall fun _ he => (ha he).elim
      obtain ⟨a,ha,hv⟩ := nhds_basis_closedBall.mem_iff.mp
        ((eventually_lt_nhds (hρ S e X h)).and hu)
      have hm (d) (hd : d ∈ Ioc 0 a) : d ∈ closedBall (0:ℝ) a := by
        rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg hd.1.le]
        exact hd.2
      exact ⟨a,fun _ => ⟨⟨ha,(hv (hm a ⟨ha,le_rfl⟩)).1⟩,
        fun d hd => (hv (hm d hd)).2⟩⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose τ hτ using hh
  exact ⟨τ,fun S e X h => (hτ S e X h).1,fun S e X h => (hτ S e X h).2⟩

namespace Mesh
variable {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {η : ℝ} {U : Y.Anchors}
    {l : Fin (S.degree+1) → Beam.Image} {i : Fin (S.degree+1)}

theorem Placed.strict (hp : Y.Placed r Z σ η U) (ha : RefinesMixed P r ρ σ)
    (ht : StrictTolerance P r ρ) (hw : w ∈ Y.tipSlots r Z σ η S)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) (U S w))
    (hi : i ∈ (plan (Y.A.edge ∘ w) (elapsed P S) (U S w) hl).strictCuts) :
    (beams (Y.A.edge ∘ w) (elapsed P S) (U S w) i).StrictReady
      (σ S (Y.A.edge ∘ w) (U S w)) := by
  have hh := (hp S w hw).1
  have hm := ha _ _ _ hh
  obtain ⟨h₁,h₂⟩ := (mem_strictCuts i).mp hi
  exact ht _ _ _ hh _ ⟨hm.1,hm.2.1.le⟩ i ((plan _ _ _ hl).corner _ h₁) h₂

theorem Centered.full_support {V : Fin (S.degree+1) → Plane}
    (hc : Y.Centered S w V d) (hw : w ∈ Y.surviving r Z S) (i : Fin (S.degree+1)) :
    Y.A.supports (w i) ⊆ closedBall (V i) d :=
  closure_minimal (hc.mask hw i) isClosed_closedBall

end Mesh
end Polygon.Transfer.NormalForm.Sectors
