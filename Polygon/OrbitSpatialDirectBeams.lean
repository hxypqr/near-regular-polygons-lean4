import Polygon.OrbitSpatialResolved
import Polygon.OrbitSpatialThinBand
import Polygon.OrbitWordParamConeSlotBeam
import Polygon.OrbitRouteUniform

/-! # Nonstationarity for every tuple of physical reflected images in a direct slot -/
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


def beams (e : Fin (k+1) → Fin N) (T : Fin (k+1) → ℝ) (X : Fin (k+1) → Plane)
    (i : Fin (k+1)) : Beam N := ⟨e i,X (previous i),X i,T i⟩

def developments (e : Fin (k+1) → Fin N) (l : Fin (k+1) → Beam.Image) (i : Fin (k+1)) :=
  (imageWord (e i) (l i).1 (l i).2).reverse

def DirectArrival (e : Fin (k+1) → Fin N) (T : Fin (k+1) → ℝ) (X : Fin (k+1) → Plane) :=
  ∀ i, cornerTime 0 (e i) (X (previous i)) (X i) ≠ T i

variable {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin N}
    {X : Fin (S.degree+1) → Plane}

lemma Reference.ordinary (hr : 0 < r) (h : Reference P r S e X)
    (hd : DirectArrival e (elapsed P S) X) (i : Fin (S.degree+1)) :
    (beams e (elapsed P S) X i).Ordinary := by
  have ht (j : Fin (S.degree+1)) (v : Fin N) : X j ≠ point v 0 :=
    dist_pos.mp ((half_pos hr).trans_le ((h.1 j).2 v))
  exact ⟨ht _ _,ht _ _,elapsed_pos S i,hd i⟩

theorem Reference.timed_images (h₅ : 5 ≤ N) (hr : 0 < r) (h : Reference P r S e X)
    (hd : DirectArrival e (elapsed P S) X)
    {l : Fin (S.degree+1) → Beam.Image}
    (hl : l ∈ Fintype.piFinset fun i => (beams e (elapsed P S) X i).images) :
    timedChoice e X (elapsed P S) (developments e l) := by
  intro i
  exact ⟨wallWord_mem _ _ _,(beams e (elapsed P S) X i).pulse_time h₅
    (normal_data hn hR).self_of_nhds (h.ordinary hr hd i) (h.1 _).1 (h.1 _).1
      (Fintype.mem_piFinset.mp hl i)⟩

theorem Reference.sliding_images (h₅ : 5 ≤ N) {m : ℕ} {A : Piece N → Prop}
    (B : Shear.Selection N A (Fin m)) (hm : 3 ≤ m)
    {P : Subdivision hn hR (∑ j, B.length j)} (hr : 0 < r)
    {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin N}
    {X : Fin (S.degree+1) → Plane} (h : Reference P r S e X)
    (hd : DirectArrival e (elapsed P S) X)
    {l : Fin (S.degree+1) → Beam.Image}
    (hl : l ∈ Fintype.piFinset fun i => (beams e (elapsed P S) X i).images) :
    ∃ i, Sliding hn hR X (developments e l) i 1 1 := by
  have ht := h.timed_images h₅ hr hd hl
  rcases h.alternatives h₅ B hm hr with ⟨i,hi⟩|⟨_,hv⟩
  · exact (hd i hi).elim
  exact (hv _ ht).uniform hr h.1 ht (elapsed_pos S)

end Polygon.Transfer.NormalForm.Sectors

