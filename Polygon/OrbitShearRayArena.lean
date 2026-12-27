import Polygon.OrbitRayUnique
import Polygon.OrbitShearMoving
import Polygon.TailArcPerimeterHull
import Polygon.OrbitFactorBody

/-! Supporting faces for the marked convex billiard. A collision
in an open edge saturates exactly one supporting inequality. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real Filter Topology OrbitMark Tail.Fan
variable {n : ℕ} [NeZero n] {x : space n} {K : Body}

def face (x : space n) (i : Fin n) := OrientedHull.line (displaced x) i

structure Arena (x : space n) (K : Body) : Prop where
  size : 3 ≤ n
  oriented : OrientedHull (displaced x)
  region : K.pts = convexHull ℝ (range (displaced x))

lemma regular (hn : 3 ≤ n) (hK : Regular n K) : Arena (0 : space n) K := by
  refine ⟨hn,(oriented_hulls hn).self_of_nhds,?_⟩
  rw [show displaced (0 : space n) = vertex n by ext i : 1; simp [displaced]]
  exact hK.2

lemma nearby (hn : 3 ≤ n) (hK : Regular n K) :
    ∀ᶠ x in 𝓝 (0 : space n), Arena x (OrbitFactor.body hn hK x) := by
  filter_upwards [oriented_hulls hn,OrbitFactor.hull_near hK (marking hn hK)] with x ho he
  exact ⟨hn,ho,OrbitFactor.body_pts hn hK he⟩

namespace Arena
variable (H : Arena x K)
include H

lemma inside (p : Plane) : p ∈ K.pts ↔ ∀ i, face x i p ≤ 1 := by
  rw [H.region]
  exact H.oriented.hull_iff _

lemma strict (p : Plane) : p ∈ interior K.pts ↔ ∀ i, face x i p < 1 := by
  rw [H.region]
  exact H.oriented.interior_iff _

lemma ends (i : Fin n) : face x i (point i x) = 1 ∧ face x i (point (i+1) x) = 1 :=
  H.oriented.ends i

lemma bound (i j : Fin n) : face x i (point j x) ≤ 1 := H.oriented.bound i j

lemma vertex_mem (i : Fin n) : point i x ∈ K.pts :=
  (H.inside _).mpr fun j => H.bound j i

lemma side_mem (i : Fin n) {p : Plane}
    (hp : p ∈ segment ℝ (point i x) (point (i+1) x)) : p ∈ frontier K.pts := by
  rw [H.region,H.oriented.frontier_eq]
  exact mem_iUnion.mpr ⟨i,hp⟩

lemma vertex_frontier (i : Fin n) : point i x ∈ frontier K.pts :=
  H.side_mem i (left_mem_segment _ _ _)

lemma successive (i : Fin n) : i+1 ≠ i ∧ i+1+1 ≠ i := by
  have h := H.size
  constructor
  · intro e
    have h₁ : (1 : Fin n) = 0 := add_left_cancel (e.trans (add_zero i).symm)
    have h₂ := congrArg Fin.val h₁
    rw [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega : 1 < n)] at h₂
    omega
  · intro e
    rw [add_assoc] at e
    have h₁ : (1 : Fin n)+1 = 0 := add_left_cancel (e.trans (add_zero i).symm)
    have h₂ := congrArg Fin.val h₁
    rw [Fin.val_add,Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1+1 < n)] at h₂
    omega

lemma hit_strict {i j : Fin n} (hne : i ≠ j) {p : Plane}
    (hp : p ∈ openSegment ℝ (point i x) (point (i+1) x)) :
    face x j p < 1 := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := hp
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h : i = j+1
  · subst i
    have hlt : face x j (point (j+1+1) x) < 1 :=
      H.oriented.off j _ (H.successive j).2 (H.successive (j+1)).1
    exact (add_lt_add_of_le_of_lt (mul_le_of_le_one_right ha.le (H.bound j (j+1)))
      (mul_lt_of_lt_one_right hb hlt)).trans_eq he
  have hlt : face x j (point i x) < 1 := H.oriented.off j _ hne h
  exact (add_lt_add_of_lt_of_le (mul_lt_of_lt_one_right ha hlt)
    (mul_le_of_le_one_right hb.le (H.bound j _))).trans_eq he

lemma hit_eq {i : Fin n} {p : Plane}
    (hp : p ∈ openSegment ℝ (point i x) (point (i+1) x)) :
    face x i p = 1 := H.oriented.line_segment i (openSegment_subset_segment _ _ _ hp)

end Arena
end Polygon.Transfer.Shear.Billiard
