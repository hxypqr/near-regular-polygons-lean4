import Polygon.OrbitRouteBoundary

/-! # Physical distance tests for the direct front and the grazing locus -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
  {x y : Plane} {e : Bool} {j : ℤ} {T : ℝ}

/-- The actual reflection words in a single short-time kernel. -/
def wallWords (i : Fin n) : Finset (List (Fin n)) :=
  {[],[i],[i+1],[i,i+1],[i+1,i]}

lemma wallWord_mem (i : Fin n) (e : Bool) (j : ℤ) :
    (imageWord i e j).reverse ∈ wallWords i := by
  unfold imageWord
  split_ifs <;> simp [wallWords]

def cornerTime (z : space n) (i : Fin n) (x y : Plane) :=
  dist x (point (i+1) z) + dist y (point (i+1) z)

def wallTime (z : space n) (i : Fin n) (x y : Plane) (T : ℝ) :=
  ∃ w ∈ wallWords i, dist (Shear.Path.iso z w y) x = T

/-- Either endpoint is a tip, the flight passes through a tip, or one
of the five straight developments has the given travel time. -/
def frontTime (z : space n) (i : Fin n) (x y : Plane) (T : ℝ) :=
  x = point (i+1) z ∨ y = point (i+1) z ∨ cornerTime z i x y = T ∨ wallTime z i x y T

lemma frame_nonzero (z : space n) (i : Fin n) (hx : x ≠ point (i+1) z) :
    centerFrame z i x ≠ 0 :=
  norm_pos_iff.mp ((point_lens z i x).symm ▸ dist_pos.mpr hx : 0 < ‖centerFrame z i x‖)

lemma misses_front (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hd : Tail.Fan.delta z i < π/2)
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (h : ¬ frontTime z i x y T) (e : Bool) :
    Avoids (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) T := by
  unfold frontTime at h
  push Not at h
  refine ⟨?_,?_⟩
  · change ‖centerFrame z i x‖ + ‖centerFrame z i y‖ ≠ T
    rw [point_lens,point_lens]
    exact h.2.2.1
  · intro j hj he
    rw [closed_distance G i hd hx hy (frame_nonzero _ _ h.1) (frame_nonzero _ _ h.2.1) hj.le] at he
    exact h.2.2.2 ⟨_,wallWord_mem i e j,he⟩

lemma graze_distance {q : Rays} (h : |angleAt q j| = π)
    (hr : 0 ≤ q.2.1) (hs : 0 ≤ q.2.2) : distanceAt q j = q.2.1+q.2.2 := by
  rw [distanceAt,Sector.imageDistance,← cos_abs (angleAt q j),h,cos_pi,
    show q.2.1^2+q.2.2^2-2*q.2.1*q.2.2*(-1) = (q.2.1 + q.2.2)^2 by ring,
    sqrt_sq (add_nonneg hr hs)]

lemma regular_angles (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hd : Tail.Fan.delta z i < π/2)
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : centerFrame z i x ≠ 0) (hy' : centerFrame z i y ≠ 0)
    (h : ¬ wallTime z i x y (cornerTime z i x y)) (e : Bool) :
    Legal (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e).1 := by
  apply legal_of_no_grazing (sub_pos.mpr (G.gap i).2)
  intro j hj
  have hh : |angleAt (physicalRays (Tail.Fan.delta z i) (centerFrame z i x)
      (centerFrame z i y) e) j| = π := hj
  apply h
  refine ⟨_,wallWord_mem i e j,?_⟩
  rw [← closed_distance G i hd hx hy hx' hy' hh.le,
    graze_distance hh (norm_nonneg _) (norm_nonneg _)]
  change ‖centerFrame z i x‖ + ‖centerFrame z i y‖ = _
  rw [point_lens,point_lens]
  rfl

end Polygon.Transfer.NormalForm.Sectors
