import Polygon.OrbitRouteArc

/-! # Cyclic stationary samples with actual reflection words -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open scoped Fin.CommRing
open Real Set Filter Topology OrbitMark
variable {n k : ℕ} [NeZero n] {z : space n} {K : Body}
  {x : Fin (k+1) → Plane} {w : Fin (k+1) → List (Fin n)} {t : ℝ}

/-- Each mark may be varied with its two neighbours held fixed.
The words are oriented from predecessor to current index. -/
structure CriticalLoop (z : space n) (K : Body) (x : Fin (k+1) → Plane)
    (w : Fin (k+1) → List (Fin n)) (t : ℝ) : Prop where
  pos : 0 < t
  inside : ∀ i, x i ∈ K.pts
  away : ∀ i j, x i ≠ point j z
  short : ∀ i, (w i).length ≤ 2
  timing : ∀ i, dist (Path.iso z (w i) (x i)) (x (i-1)) = t
  stationary : ∀ i, CriticalAt K (fun p => dist (Path.iso z (w i) p) (x (i-1)) +
    dist (Path.iso z (w (i+1)) (x (i+1))) p) (x i)

namespace CriticalLoop
variable (h : CriticalLoop z K x w t)
include h

lemma test (i : Fin (k+1)) :
    CriticalAt K (broken (Path.iso z (w i).reverse (x (i-1)))
      (Path.iso z (w (i+1)) (x (i+1)))) (x i) := by
  have he : broken (Path.iso z (w i).reverse (x (i-1)))
      (Path.iso z (w (i+1)) (x (i+1))) =
      fun p => dist (Path.iso z (w i) p) (x (i-1)) +
        dist (Path.iso z (w (i+1)) (x (i+1))) p := by
    funext p
    rw [broken,dist_comm p (Path.iso z (w (i+1)) _),dist_eq_norm,reverse_length,←dist_eq_norm]
  rw [he]
  exact h.stationary i

lemma link (i : Fin (k+1)) :
    StationaryArc z K (x (i-1)) (Path.iso z (w i) (x i))
      (Path.iso z (w i).reverse (x (i-1))) (x i) 1 t := by
  rw [← h.timing i]
  exact .direct _ _ _ (h.short i) ((h.timing i).symm ▸ h.pos)

theorem stretch (i : Fin (k+1)) (m : ℕ) :
    StationaryArc z K (x (i-1)) (Path.iso z (w i) (x i))
      (Path.iso z (w (i+(m : Fin (k+1)))).reverse (x (i+(m : Fin (k+1))-1))) (x (i+(m : Fin (k+1))))
      (m+1) (((m:ℝ)+1)*t) := by
  induction m with
  | zero => simpa using h.link i
  | succ m ih =>
    have hl := h.link (i+(m : Fin (k+1))+1)
    rw [add_sub_cancel_right] at hl
    have hh := ih.join hl (h.inside _) (h.away _) (h.test _)
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc i,add_sub_cancel_right,add_mul _ 1,one_mul]
    exact hh

theorem unfold_return (H : Arena z K) (G : Tail.Fan.NormalData K z) :
    ∃ w' : List (Fin n), w'.length ≤ 3*(k+1) ∧
      doubled w' z = ((k:ℝ)+1)*t := by
  have hs := h.stretch 0 k
  have hk : (0:Fin (k+1))+(k : Fin (k+1)) = 0-1 := by
    apply eq_sub_iff_add_eq.mpr
    rw [zero_add,← Nat.cast_succ,Fin.natCast_self]
  rw [hk] at hs
  have ht := h.test (0-1)
  rw [sub_add_cancel] at ht
  exact hs.loop H G (h.inside _) (h.away _) ht

end CriticalLoop
end Polygon.Transfer.Shear.Billiard
