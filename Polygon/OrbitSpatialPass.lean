import Polygon.OrbitSpatialProducts

/-! # Inclusion and exclusion on the actual partition labels -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)

open scoped Classical
def farMask (r : ℝ) (j : Fin Y.A.count) : ℂ := if Y.nearTip r j then 0 else 1

def passMask (r : ℝ) (E : Finset (Fin (P.n+1))) (i : Fin (P.n+1)) (j : Fin Y.A.count) :=
  if i ∈ E then (1:ℂ) else Y.farMask r j

theorem pass_prod (r : ℝ) (E : Finset (Fin (P.n+1))) (w : Y.Word) :
    ∏ i, Y.passMask r E i (w i) =
      ∏ i ∈ Finset.univ \ E, Y.farMask r (w i) := by
  unfold passMask
  rw [Finset.prod_ite]
  have h : Finset.univ.filter (fun i => i ∉ E) = Finset.univ \ E := by ext; simp
  rw [Finset.prod_const_one,one_mul,h]

theorem select_expand (r : ℝ) (S : Finset (Fin (P.n+1))) (w : Y.Word) :
    ∏ i, Y.selectMask r S i (w i) = ∑ E ∈ S.powerset,
      (-1:ℂ)^(S \ E).card * ∏ i, Y.passMask r E i (w i) := by
  have he i : Y.selectMask r S i (w i) =
      if i ∈ S then (1:ℂ) + -Y.farMask r (w i) else Y.farMask r (w i) := by
    by_cases hi : i ∈ S <;> by_cases hj : Y.nearTip r (w i) <;>
      simp [selectMask,farMask,hi,hj]
  simp_rw [he,Y.pass_prod]
  rw [Finset.prod_ite]
  have hs : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have ht : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [hs,ht,Finset.prod_add,Finset.sum_mul]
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
  rw [h,Finset.prod_union hd,Finset.prod_const_one,one_mul,show (∏ i ∈ S \ E,
      -Y.farMask r (w i)) = ∏ i ∈ S \ E, (-1:ℂ)*Y.farMask r (w i) by simp,
    Finset.prod_mul_distrib,Finset.prod_const,mul_assoc]

end Mesh
end Polygon.Transfer.NormalForm.Sectors
