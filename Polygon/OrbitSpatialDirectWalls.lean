import Polygon.OrbitSpatialDoublePulse

/-! # One common radius for all image tuples with no visit to a tip -/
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

open Shear Shear.Billiard CornerRate Cone.Slab Cone.Slab.Slice
open scoped ContDiff
variable {k : ℕ}


variable {e : Fin (k+1) → Fin N} {T : Fin (k+1) → ℝ}
    {X : Fin (k+1) → Plane} {l : Fin (k+1) → Beam.Image}
    {i : Fin (k+1)} {d : ℝ}


lemma InteriorWall.shrink {w : Fin (k+1) → List (Fin N)}
    (hw : InteriorWall hn hR w X i d) {δ : ℝ} (hd : δ ≤ d) :
    InteriorWall hn hR w X i δ := by
  intro W V f hf hs m
  obtain ⟨C,hC,hb⟩ := hw W V f hf (hs.trans (closedBall_subset_closedBall hd)) m
  refine ⟨C,hC,fun h hh z hz Y hy p hp q hq => ?_⟩
  exact hb h hh z (closedBall_subset_closedBall hd hz) Y (closedBall_subset_closedBall hd hy)
    p (closedBall_subset_closedBall hd hp) q (closedBall_subset_closedBall hd hq)

def DirectWalls (hn : 3 ≤ N) (hR : Regular N R) (e : Fin (k+1) → Fin N)
    (T : Fin (k+1) → ℝ) (X : Fin (k+1) → Plane) (d : ℝ) :=
  ∀ l ∈ Fintype.piFinset (fun i => (beams e T X i).images),
    ∃ i, InteriorWall hn hR (developments e l) X i d

theorem Reference.direct_walls (h₅ : 5 ≤ N) {m : ℕ} {A : Piece N → Prop}
    (B : Shear.Selection N A (Fin m)) (hm : 3 ≤ m)
    {P : Subdivision hn hR (∑ j, B.length j)} (hr : 0 < r)
    {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin N}
    {X : Fin (S.degree+1) → Plane} (h : Reference P r S e X)
    (hd : DirectArrival e (elapsed P S) X) :
    ∀ᶠ d in 𝓝 (0:ℝ), DirectWalls hn hR e (elapsed P S) X d := by
  unfold DirectWalls
  rw [eventually_all_finset]
  intro l hl
  obtain ⟨i,hi⟩ := h.sliding_images h₅ B hm hr hd hl
  obtain ⟨δ,hδ,hf⟩ := hi.interior
  exact (eventually_lt_nhds hδ).mono fun d hd => ⟨i,hf.shrink hd.le⟩

theorem InteriorWall.signed (hh : InteriorWall hn hR (developments e l) X i d)
    (T : Fin (k+1) → ℝ) (W V : Slab) (f : Plane → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ closedBall (X i) d) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ closedBall (0:space N) d,
      ∀ Y ∈ closedBall X d, ∀ p ∈ closedBall (1:ℝ) d, ∀ q ∈ closedBall (1:ℝ) d,
        ∀ t t' : ℝ, ‖∫ y in interior (body hn hR z).pts,
          doublePulse e T X l i W V f h z Y p q t t' y‖ ≤ C*h^m := by
  simp_rw [norm_doublePulse]
  exact hh W V f hf hs m

end Polygon.Transfer.NormalForm.Sectors

