import Polygon.OrbitSpatialCutoff

/-! # Only isolated vertex factors survive the smooth product expansion -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


def Isolated (S : Finset (Fin (n+1))) := ∀ i ∈ S, previous i ∉ S

open scoped Classical in
noncomputable def isolatedSets (n : ℕ) : Finset (Finset (Fin (n+1))) :=
  Finset.univ.powerset.filter Isolated

namespace CornerCutoff
variable {r : ℝ} (b : CornerCutoff N r)

def weight (S : Finset (Fin (n+1))) (X : Fin (n+1) → Plane) :=
  (∏ i ∈ S, (1-b.far (X i))) * ∏ i ∈ Finset.univ \ S, b.far (X i)

lemma weight_continuous (S : Finset (Fin (n+1))) : Continuous (b.weight S) := by
  have h := b.smooth.continuous
  unfold weight
  fun_prop

lemma weight_range (S : Finset (Fin (n+1))) (X : Fin (n+1) → Plane) :
    b.weight S X ∈ Icc (0:ℝ) 1 := by
  have h i := (b.range (X i)).1
  have h' i := sub_nonneg.mpr (b.range (X i)).2
  exact ⟨mul_nonneg (Finset.prod_nonneg fun i _ => h' i) (Finset.prod_nonneg fun i _ => h i),
    mul_le_one₀ (Finset.prod_le_one (fun i _ => h' i) fun i _ => sub_le_self _ (h i))
      (Finset.prod_nonneg fun i _ => h i)
      (Finset.prod_le_one (fun i _ => h i) fun i _ => (b.range _).2)⟩

lemma weight_zero {S : Finset (Fin (n+1))} {X : Fin (n+1) → Plane}
    (hx : Clear N r X) (hs : ¬ Isolated S) : b.weight S X = 0 := by
  unfold Isolated at hs
  push Not at hs
  obtain ⟨i,hi,hp⟩ := hs
  have he : ∃ j ∈ S, InteriorCut N r (X j) :=
    (hx i).elim (fun h => ⟨_,hp,h⟩) fun h => ⟨_,hi,h⟩
  obtain ⟨j,hj,ha⟩ := he
  unfold weight
  rw [Finset.prod_eq_zero hj (show 1-b.far (X j) = 0 by rw [b.plateau _ ha,sub_self]),zero_mul]

theorem isolated_partition {X : Fin (n+1) → Plane} (hx : Clear N r X) :
    ∑ S ∈ isolatedSets n, b.weight S X = 1 := by
  classical
  unfold isolatedSets
  rw [Finset.sum_filter]
  calc
    _ = ∑ S ∈ Finset.univ.powerset, b.weight S X := by
      apply Finset.sum_congr rfl
      intro S _
      split
      · rfl
      · exact (b.weight_zero hx (by assumption)).symm
    _ = 1 := by
      unfold weight
      rw [← Finset.prod_add]
      simp

end CornerCutoff
end Polygon.Transfer.NormalForm.Sectors
