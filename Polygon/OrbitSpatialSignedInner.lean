import Polygon.OrbitSpatialCentered
import Polygon.OrbitWordParamConeSlotSigned

/-! # A uniform rapid inner integral on the support of the remaining cycle -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Cone.Slab.Slice
open scoped ContDiff

namespace Mesh
variable {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {x : space N} {s d : ℝ} {i : Fin (S.degree+1)}
    {X : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ}
    {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


def signedPath (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (Z : Slab) (V : Fin (S.degree+1) → Plane) (l : Fin (S.degree+1) → Beam.Image)
    (z : space N) (h : ℝ) : Pulse S :=
  fun i u v q => Beam.sign (l i) *
    (beams (Y.A.edge ∘ w) (elapsed P S) V i).pulse (l i) (Y.slotApertures Z S i)
      z u v h q (elapsed P S i)

lemma signedPair (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (Z : Slab) (V : Fin (S.degree+1) → Plane) (l : Fin (S.degree+1) → Beam.Image)
    (z : space N) (h : ℝ) (i : Fin (S.degree+1)) (X : Fin S.degree → Plane)
    (Q : Fin (S.degree+1) → ℝ) (y : Plane) :
    Y.imagePair S w i (Y.signedPath S w Z V l z h) X Q =
      doublePulse (Y.A.edge ∘ w) (elapsed P S) V l i (Y.slotApertures Z S i)
        (Y.slotApertures Z S (i+1)) (Y.A.m (w i)).f h z (splice i X y)
          (Q i) (Q (i+1)) (elapsed P S i) (elapsed P S (i+1)) := by
  have hn := S.enough (by linarith [P.steps])
  funext u
  unfold doublePulse
  rw [splice_other (previous_distinct hn i),splice_other (step_distinct hn i)]
  rfl


def InBand (C D : Cutoff) (d : ℝ) : Prop :=
  ∀ a : TimeSlot, ∀ x : ℝ, (a.bandpass C D).band.weight x ≠ 0 → dist x 1 < d

theorem signed_inner (hc : Y.Centered S w V d) (hw : w ∈ Y.surviving r Z S)
    (hd : 0 < d) (hb : InBand C D d)
    (hh : InteriorWall hn hR (developments (Y.A.edge ∘ w) l) V i d) (x : space N) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ X Q, Y.imageOuter C D (domain hn hR x h s) h S w i
        (Y.signedPath S w Z V l (h • s • x) h) X Q ≠ 0 →
        ‖∫ y in interior (domain hn hR x h s).pts, Y.imagePair S w i
          (Y.signedPath S w Z V l (h • s • x) h) X Q y‖ ≤ M*h^m := by
  obtain ⟨U,hU⟩ := Y.realizes hw
  obtain ⟨M,hM,he⟩ := hh.signed (elapsed P S) (Y.slotApertures Z S i)
    (Y.slotApertures Z S (i+1)) _ (Y.fine.smooth.smooth _) (hc.mask hw i) m
  have hu : ∀ᶠ z in 𝓝 (0:space N), z ∈ closedBall (0:space N) d := closedBall_mem_nhds _ hd
  refine ⟨M,hM,?_⟩
  filter_upwards [Cone.along_arc x hu,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h hv h₀ h₁ s hs X Q ho
  have ht := hc _ (developed_splice ho (hU i))
  have hq (j : Fin (S.degree+1)) : Q j ∈ closedBall (1:ℝ) d :=
    mem_closedBall.mpr (hb _ _ ((developed_support ho).2 j)).le
  rw [Y.signedPair S w Z V l _ h i X Q (U i)]
  exact he h ⟨h₀,h₁.le⟩ _ (hv s hs) _ ht _ (hq i) _ (hq (i+1)) _ _

end Mesh
end Polygon.Transfer.NormalForm.Sectors

