import Polygon.OrbitSpatialPartition

/-! # Expansion into identity cuts and smooth factors vanishing near vertices -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


namespace CornerCutoff
variable {r : ℝ} (b : CornerCutoff N r)

def exterior (E : Finset (Fin (n+1))) (X : Fin (n+1) → Plane) :=
  ∏ i ∈ Finset.univ \ E, b.far (X i)

lemma exterior_range (E : Finset (Fin (n+1))) (X : Fin (n+1) → Plane) :
    b.exterior E X ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (b.range (X i)).1,
   Finset.prod_le_one (fun i _ => (b.range (X i)).1) fun i _ => (b.range (X i)).2⟩

lemma exterior_continuous (E : Finset (Fin (n+1))) : Continuous (b.exterior E) := by
  have h := b.smooth.continuous
  unfold exterior
  fun_prop

lemma exterior_support {E : Finset (Fin (n+1))} {X : Fin (n+1) → Plane}
    (h : b.exterior E X ≠ 0) (i : Fin (n+1)) (hi : i ∉ E) : InteriorCut N (r/2) (X i) := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩)
    (b.vanish (X i) he))

theorem expand_weight (S : Finset (Fin (n+1))) (X : Fin (n+1) → Plane) :
    b.weight S X = ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card * b.exterior E X := by
  unfold weight
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro E he
  have hn := Finset.mem_powerset.mp he
  have h : Finset.univ \ E = (S \ E) ∪ (Finset.univ \ S) := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
    have : i ∈ E → i ∈ S := fun he => hn he
    tauto
  have hd : Disjoint (S \ E) (Finset.univ \ S) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1
  unfold exterior
  rw [h,Finset.prod_union hd,Finset.prod_const_one,one_mul,show (∏ i ∈ S \ E, -b.far (X i)) =
      ∏ i ∈ S \ E, (-1:ℝ)*b.far (X i) by simp,
    Finset.prod_mul_distrib,Finset.prod_const,mul_assoc]

end CornerCutoff
end Polygon.Transfer.NormalForm.Sectors
