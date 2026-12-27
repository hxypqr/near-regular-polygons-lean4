import Polygon.OrbitSpatialDirectWalls
import Polygon.OrbitHexWaveSommerfeldImageSlice

/-! # Localization of the active mask and the free variables in each developed image -/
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


def Centered (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (V : Fin (S.degree+1) → Plane) (d : ℝ) :=
  ∀ X' : Fin (S.degree+1) → Plane, (∀ i, X' i ∈ Y.A.supports (w i)) →
    X' ∈ closedBall V d

lemma Centered.mask (hy : Y.Centered S w V d) (hw : w ∈ Y.surviving r Z S)
    (i : Fin (S.degree+1)) : Function.support (Y.A.m (w i)).f ⊆ closedBall (V i) d := by
  obtain ⟨U,hU⟩ := Y.realizes hw
  intro y hf
  have ht : ∀ j, Function.update U i y j ∈ Y.A.supports (w j) := by
    intro j
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      exact subset_tsupport _ hf
    rw [Function.update_of_ne he]
    exact hU j
  have hm := mem_closedBall.mp (hy _ ht)
  have hh := (dist_le_pi_dist (Function.update U i y) V i).trans hm
  simpa only [Function.update_self,mem_closedBall] using hh

theorem developed_support {G : Pulse S} (ho : Y.imageOuter C D K h S w i G X Q ≠ 0) :
    (∀ j, j ≠ i → splice i X 0 j ∈ interior K.pts ∧
      splice i X 0 j ∈ Y.A.supports (w j)) ∧
    ∀ j, ((S.label j).bandpass C D).band.weight (Q j) ≠ 0 := by
  unfold imageOuter at ho
  have hu := left_ne_zero_of_mul (left_ne_zero_of_mul ho)
  have hm := left_ne_zero_of_mul hu
  have hf := right_ne_zero_of_mul hu
  constructor
  · have hx : X ∈ {U : Fin S.degree → Plane | ∀ j, j ≠ i → splice i U 0 j ∈ interior K.pts} := by
      by_contra hn
      exact hm (indicator_of_notMem hn _)
    rw [outerMasks,indicator_of_mem hx] at hm
    intro j hj
    refine ⟨hx j hj,subset_tsupport _ ?_⟩
    intro he
    exact hm (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩) he)
  intro j he
  apply hf
  unfold slotFrequency
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Cutoff.chi,he,zero_mul,Complex.ofReal_zero])

lemma developed_splice {G : Pulse S} (ho : Y.imageOuter C D K h S w i G X Q ≠ 0)
    {y : Plane} (hy : y ∈ Y.A.supports (w i)) :
    ∀ j, splice i X y j ∈ Y.A.supports (w j) := by
  intro j
  by_cases hj : j = i
  · rwa [hj,splice_same]
  rw [splice_other hj]
  exact ((developed_support ho).1 j hj).2



end Mesh
end Polygon.Transfer.NormalForm.Sectors

