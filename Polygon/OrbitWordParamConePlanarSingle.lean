import Polygon.OrbitWordParamConePlanarWindow

/-! # Geometric criterion for just the Euclidean planar kernel -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}


lemma straight_route (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : x ≠ point (i+1) 0) (hy' : y ≠ point (i+1) 0) :
    (0 : ℤ) ∈ routes i x y (dist x y) false := by
  have hx₀ := frame_nonzero 0 i hx'
  have hy₀ := frame_nonzero 0 i hy'
  have h₁ := (closed_reading G i hx hx₀).1
  have h₂ := (closed_reading G i hy hy₀).1
  have hv : visible (readings i x y 0 false) 0 := by
    change |Sector.azimuth (centerFrame 0 i x) - Sector.azimuth (centerFrame 0 i y)
      + 2*(↑(0:ℤ):ℝ)*(π-Tail.Fan.delta (0:space N) i)| < π
    simp only [Int.cast_zero,mul_zero,zero_mul,add_zero,abs_lt]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,(G.gap i).1]
  refine (mem_arrivals (x:=readings i x y 0 false) (sub_pos.mpr (G.gap i).2) _).mpr ⟨hv,?_⟩
  refine (closed_distance G i (obtuse_zero h₅ i) hx hy hx₀ hy₀ hv.le).trans ?_
  exact dist_comm y x

lemma straight_exact {e : Bool} {j : ℤ}
    (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : x ≠ point (i+1) 0) (hy' : y ≠ point (i+1) 0) (hT : 0 < T)
    (hm : ∀ w ∈ wallWords i, w ≠ [] → dist (Shear.Path.iso 0 w y) x ≠ T)
    (hj : j ∈ routes i x y T e) : e = false ∧ j = 0 := by
  have he := (route_data h₅ G hx hy hx' hy' hT e j hj).1
  have hh : (imageWord i e j).reverse = [] := by
    by_contra hn
    exact hm _ (wallWord_mem i e j) hn he
  cases e with
  | false =>
    refine ⟨rfl,?_⟩
    by_contra hn
    simp only [imageWord,Bool.false_eq_true,↓reduceIte,hn] at hh
    split at hh <;> simp at hh
  | true =>
    simp only [imageWord,↓reduceIte] at hh
    split at hh <;> simp at hh

theorem straight_window (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : x ≠ point (i+1) 0) (hy' : y ≠ point (i+1) 0) (hT : 0 < T)
    (ht : cornerTime 0 i x y ≠ T) (hd : dist x y = T)
    (hm : ∀ w ∈ wallWords i, w ≠ [] → dist (Shear.Path.iso 0 w y) x ≠ T) :
    Replaced i x y T (fun W _ a b => W.planar (dist a b)) := by
  apply single_window h₅ G hx' hy' hT ht
  · ext j
    rw [Finset.mem_singleton]
    constructor
    · exact fun hj => (straight_exact h₅ G hx hy hx' hy' hT hm hj).2
    rintro rfl
    rw [← hd]
    exact straight_route h₅ G hx hy hx' hy'
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  exact Bool.noConfusion (straight_exact h₅ G hx hy hx' hy' hT hm hj).1

end Polygon.Transfer.NormalForm.Sectors
