import Polygon.OrbitSpatialGates

/-! # Pointwise description of the common exterior multiplier -/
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

open scoped Classical ContDiff

def outsideSet (r : ℝ) := Finset.univ.filter fun i => ¬ Y.nearTip r i

def exteriorField (r : ℝ) (x : Plane) : ℂ :=
  ∑ i ∈ Y.outsideSet r, (Y.A.m i).f x

theorem exterior_regular (r : ℝ) :
    ContDiff ℝ ∞ (Y.exteriorField r) ∧ HasCompactSupport (Y.exteriorField r) := by
  have he (S : Finset (Fin Y.A.count)) :
      ContDiff ℝ ∞ (fun x => ∑ i ∈ S, (Y.A.m i).f x) ∧
      HasCompactSupport (fun x => ∑ i ∈ S, (Y.A.m i).f x) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiff_const,HasCompactSupport.zero⟩
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(Y.fine.smooth.smooth i).add ih.1,(Y.fine.smooth.support i).add ih.2⟩
  exact he _

theorem exterior_apply (r : ℝ) (v : Ambient) :
    ∀ᵐ x ∂volume, Y.exteriorMult r v x = Y.exteriorField r x * v x := by
  have he : Y.exteriorMult r = ∑ j ∈ Y.outsideSet r, (Y.A.m j).multiplier := by
    unfold exteriorMult outsideSet
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : Y.nearTip r i <;> simp [farMask,hi]
  rw [he,_root_.sum_apply]
  filter_upwards [Lp.coeFn_finsetSum (Y.outsideSet r) (fun i => (Y.A.m i).multiplier v),
    ae_all_iff.mpr (fun i => (Y.A.m i).clip_ae v)] with x hx hg
  rw [hx,Finset.sum_apply,exteriorField,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => hg i

theorem exterior_zero (hε : 4*Y.ε ≤ r) (x : Plane) (hx : ¬ InteriorCut N (r/2) x) :
    Y.exteriorField r x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_contra h
  exact hx (Y.far_support hε (Finset.mem_filter.mp hi).2 (subset_tsupport _ h))

theorem exterior_one (r : ℝ) (x : Plane) (hx : InteriorCut N r x)
    (he : ∑ i, (Y.A.m i).f x = 1) : Y.exteriorField r x = 1 := by
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) he
  intro i hi hu
  by_contra h
  exact hu (Finset.mem_filter.mpr ⟨hi,fun hn => hn _ (subset_tsupport _ h) hx⟩)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
