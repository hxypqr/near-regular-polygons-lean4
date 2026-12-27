import Polygon.OrbitSpatialWeightedDirection

/-! # Nonzero momentum defect for every choice of positive frequencies -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Angular
open Cone Cone.Slab.Slice
variable {n k : ℕ} [NeZero n] {a b y d : Plane} {p q : ℝ}


def focusTriple (w : Fin (k+1) → List (Fin n)) (X : Fin (k+1) → Plane)
    (i : Fin (k+1)) (p q : ℝ) : Foci :=
  (X i,Path.iso 0 (w i).reverse (X (previous i)),
    Path.iso 0 (w (i+1)) (X (i+1)),p,q)

lemma reversed_distance (w : List (Fin n)) (x y : Plane) :
    dist y (Path.iso 0 w.reverse x) = dist (Path.iso 0 w y) x := by
  rw [dist_eq_norm,dist_eq_norm,reverse_length]

theorem HasVariation.positive {K : Body} {w : Fin (k+1) → List (Fin n)}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    (hv : HasVariation K X w) (hw : timedChoice e X T w) (ht : ∀ i, 0 < T i) :
    ∃ i, ∀ p q : ℝ, 0 < p → 0 < q → ∃ v, Good v (focusTriple w X i p q) := by
  obtain ⟨i,d,_,hd⟩ := hv
  have h₁ := (hw i).2
  rw [← reversed_distance] at h₁
  have h₂ := (hw (i+1)).2
  rw [previous_sub,add_sub_cancel_right,dist_comm] at h₂
  refine ⟨i,fun p q hp hq => weighted_direction (d:=d)
    (dist_pos.mp ((ht i).trans_eq h₁.symm))
    (dist_pos.mp ((ht _).trans_eq h₂.symm)) ?_ hp hq⟩
  have he (z : Plane) : adjoining 0 w X i z =
      broken (Path.iso 0 (w i).reverse (X (previous i)))
        (Path.iso 0 (w (i+1)) (X (i+1))) z := by
    rw [adjoining,broken,reversed_distance,dist_comm _ z]
  simp_rw [he] at hd
  exact hd

end Polygon.Transfer.NormalForm.Sectors
