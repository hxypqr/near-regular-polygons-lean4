import Polygon.OrbitSpatialClear

/-! # Smooth partition between the vertex disks and their exterior -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

open scoped ContDiff

structure CornerCutoff (N : ℕ) [NeZero N] (r : ℝ) where
  far : Plane → ℝ
  smooth : ContDiff ℝ ∞ far
  range : ∀ x, far x ∈ Icc (0:ℝ) 1
  vanish : ∀ x, ¬ InteriorCut N (r/2) x → far x = 0
  plateau : ∀ x, InteriorCut N r x → far x = 1

theorem corner_cutoff (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r) :
    Nonempty (CornerCutoff N r) := by
  let b (i : Fin N) : ContDiffBump (tip i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (x : Plane) := ∏ i : Fin N, (1 - b i x)
  refine ⟨⟨f,?_,?_,?_,?_⟩⟩
  · have hh (s : Finset (Fin N)) : ContDiff ℝ ∞ (fun x : Plane => ∏ i ∈ s, (1-b i x)) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact contDiff_const
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (contDiff_const.sub (b i).contDiff).mul ih
    exact hh _
  · intro x
    have h i : 0 ≤ 1-b i x := sub_nonneg.mpr (b i).le_one
    exact ⟨Finset.prod_nonneg (fun i _ => h i),
      Finset.prod_le_one (fun i _ => h i) (fun i _ => sub_le_self _ (b i).nonneg)⟩
  · intro x hx
    unfold InteriorCut at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (sub_eq_zero.mpr ((b i).one_of_mem_closedBall (Metric.mem_closedBall.mpr hi)).symm)
  · intro x hx
    exact Finset.prod_eq_one fun i _ => by rw [(b i).zero_of_le_dist (hx i).le,sub_zero]

end Polygon.Transfer.NormalForm.Sectors
