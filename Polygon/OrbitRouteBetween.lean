import Polygon.OrbitRouteCorners
import Polygon.OrbitRoutePartition

/-! # Stationary developments between consecutive tip arrivals -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard CutOrder
open scoped Fin.CommRing
variable {n k r : ℕ} [NeZero n] [NeZero r] {K : Body}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {C : CornerPlan e T X}

def radial (e : Fin (k+1) → Fin n) (X : Fin (k+1) → Plane) (i : Fin (k+1)) :=
  dist (X i) (tip (e i+1))

theorem corner_prefix (h : C.Located K) (hv : ¬C.Varies K) {i : Fin (k+1)} (hi : i ∈ C.cuts)
    (d : ℕ) (hu : ∀ j < d, i + (Nat.cast j : Fin (k+1)) + 1 ∉ C.cuts) :
    ContactArc (0:space n) K (tip (e i+1)) (X i)
      (C.before (i + (Nat.cast d : Fin (k+1)))) (X (i + (Nat.cast d : Fin (k+1))))
      (1+d) (radial e X i + ∑ j ∈ Finset.range d, T (i + (Nat.cast j : Fin (k+1)) + 1)) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero,add_zero,Finset.range_zero,Finset.sum_empty,before,if_pos hi,radial]
    exact .free _ _ (h.off i _).symm
  | succ d ih =>
    have hf := Located.step C h _ (hu d (Nat.lt_succ_self d))
    rw [Nat.cast_succ,← add_assoc i,Finset.sum_range_succ,← add_assoc (radial e X i)]
    exact (ih (fun j hj => hu j (Nat.lt_succ_of_lt hj))).join hf
      (h.inside _) (h.off _) (C.critical hv _)

variable (hc : C.cuts.card = r)

def label (i : Fin r) := e (atSlot hc i) + 1
def start (i : Fin r) := X (atSlot hc i)
def last (i : Fin r) := X (atSlot hc (i+1)-1)
def length (i : Fin r) :=
  radial e X (atSlot hc i) + charge hc T i - radial e X (atSlot hc (i+1))

theorem duration : ∑ i, length hc i = ∑ j, T j := by
  have he : (∑ i, radial e X (atSlot hc (i+1))) = ∑ i, radial e X (atSlot hc i) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin r)) (fun i => radial e X (atSlot hc i))
  rw [show length hc = fun i => radial e X (atSlot hc i) + charge hc T i -
    radial e X (atSlot hc (i+1)) from rfl,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    he,partition]
  ring

theorem arc (h : C.Located K) (hv : ¬C.Varies K) (i : Fin r) :
    ContactArc (0:space n) K (tip (label hc i)) (start hc i) (last hc i)
      (tip (label hc (i+1))) (1+between hc i+1) (length hc i) := by
  have hp := corner_prefix h hv (marked hc i) _ (no_intermediate hc i)
  have hq := C.critical hv (atSlot hc (i+1)-1)
  have he := eq_sub_of_add_eq (arrival hc i)
  rw [he] at hp
  rw [after,sub_add_cancel,if_pos (marked hc (i+1))] at hq
  have ht := C.corner _ (marked hc (i+1))
  rw [cornerTime,previous_sub] at ht
  have hl : length hc i =
      (radial e X (atSlot hc i) +
        ∑ j ∈ Finset.range (between hc i), T (atSlot hc i + (Nat.cast j : Fin (k+1)) + 1)) +
      dist (tip (e (atSlot hc (i+1))+1)) (X (atSlot hc (i+1)-1)) := by
    rw [length,charge,Finset.sum_range_succ,CutOrder.arrival,dist_comm (tip _)]
    unfold radial tip
    linarith
  rw [hl]
  exact hp.join (.free _ _ (h.off _ _)) (h.inside _) (h.off _) hq

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
