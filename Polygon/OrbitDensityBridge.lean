import Polygon.OrbitDensityScale

/-! # Transport to the actual set of direct slots -/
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

lemma direct (hw : Y.A.edge ∘ w = e) :
    (I.atWord hw).J = directSet e (elapsed P S) X := by
  subst e
  exact compl_compl _

lemma action (hw : Y.A.edge ∘ w = e) (z : space N) (v : CycleSpace S.degree) :
    (I.atWord hw).join.phaseAt z v =
      Y.slotPhase S w X (directSet e (elapsed P S) X) l z v := by
  rw [(I.atWord hw).flat_action (I.flat hw),I.direct hw]
  rfl

lemma order (hw : Y.A.edge ∘ w = e) :
    (I.atWord hw).order = (directSet e (elapsed P S) X)ᶜ.card := by
  subst e
  rfl

lemma transport {J K : Finset (Fin (S.degree+1))} (hj : J = K)
    (V : Y.SeriesBundle Z S w K) (ho : ∀ i hi, (V i hi).OpenTable) :
    ∃ W : Y.SeriesBundle Z S w J, (∀ i hi, (W i hi).OpenTable) ∧
      ∀ (l : Fin (S.degree+1) → Beam.Image) (C D : Cutoff) (k : ℕ),
        Y.freeInterpolation S w J W l C D k = Y.freeInterpolation S w K V l C D k := by
  subst K
  exact ⟨V,ho,fun _ _ _ _ => rfl⟩

variable (F : Mobile Y Z) (hw : Y.A.edge ∘ w = e)
    (m : Fin (S.degree+1) → Option (Fin N)) (a : ℝ)
    (V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X)) (C D : Cutoff)

def Realized : Prop :=
  let c := I.atWord hw
  ∃ (W : Y.SeriesBundle Z c.S c.w c.J) (b : c.Field → ℝ),
    (∀ x, c.Subordinate (c.boxFor x) W C D (c.wallGate F m a) b) ∧
    HasCompactSupport b ∧
    ∀ x : space N, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ k v,
      c.sectionSymbol x W C D k (c.wallGate F m a) b (h,s) v =
        (a:ℂ) * Unfold.gate F w m (h • s • x) v.1 *
          Y.freeInterpolation S w (directSet e (elapsed P S) X) V l C D k (h,h • s • x,v)

set_option maxHeartbeats 1500000 in
lemma realize {δ r : ℝ} (hd : 0 < δ) (hr : 2*δ < r)
    (hs : ∀ j, Y.A.supports (w j) ⊆ closedBall (X j) δ)
    (hm : ∀ j i, m j = some i → X j ∈ Shear.Billiard.edge 0 i)
    (ht : ∀ i, diskChart 0 R (X i) r (m i))
    (hu : ∀ v ∈ closedBall (X,(1:Samples S.degree)) (2*δ),
        ∀ᶠ y in 𝓝 v, (I.atWord hw).Good ((I.atWord hw).boxFor 0) y)
    (ho : ∀ i hi, (V i hi).OpenTable) (hc : Away C) (hd' : Away D) (hb : Mesh.InBand C D δ) :
    I.Realized F hw m a V C D := by
  obtain ⟨W,hW,he⟩ := transport (I.direct hw) V ho
  obtain ⟨b,A,hb',hu⟩ := (I.atWord hw).folded_symbol F (I.room_at hw) (I.unit hw) a
    (by positivity : 0 < 2*δ) (by linarith : δ ≤ 2*δ/2) hr hs hm ht hu W hW hc hd' hb
  refine ⟨W,b,A,hb',fun x => ?_⟩
  filter_upwards [hu x] with h hh s hs' k v
  exact (hh s hs' k v).trans (congrArg
    (fun u : ℂ => (a:ℂ) * Unfold.gate F w m (h • s • x) v.1 * u)
    (congrFun (he l C D k) (h,h • s • x,v)))

end Seed
end Mesh
end Polygon.Transfer.NormalForm.Sectors
