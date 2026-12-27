import Polygon.OrbitHexWindowExactWindows
import Polygon.OrbitSpatialPlateau

/-! # The actual exterior masks give a corner cutoff on the closed hexagon

The masks need not sum to one off the polygon. Add a smooth compensator
only where the total is small, then divide by the strictly positive total.
This leaves each weight unchanged on the polygon, including its boundary. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

namespace Mesh
variable (Y : Mesh P)

def cell (j : Fin Y.A.count) (x : Plane) := ((Y.A.m j).f x).re

lemma cell_smooth (j : Fin Y.A.count) : ContDiff ℝ ∞ (Y.cell j) :=
  Complex.reCLM.contDiff.comp (Y.fine.smooth.smooth j)

lemma cell_value (j : Fin Y.A.count) (x : Plane) :
    Y.cell j x ∈ Icc (0:ℝ) 1 ∧ (Y.A.m j).f x = ↑(Y.cell j x) := by
  obtain ⟨y,hy,he⟩ := Y.fine.smooth.values j x
  simpa only [cell,he,Complex.ofReal_re,and_true] using hy

lemma cell_partition {x : Plane} (hx : x ∈ R.pts) : ∑ j, Y.cell j x = 1 := by
  have h : EqOn (fun y => ∑ j, Y.cell j y) (fun _ => (1:ℝ)) (interior R.pts) := by
    intro y hy
    rw [← Shear.regular_zero hn hR] at hy
    have he := Y.fine.valid.self_of_nhds.2.1 y hy
    simpa only [cell,Complex.re_sum,Complex.one_re] using congrArg Complex.re he
  apply h.closure (continuous_finsetSum _ fun j _ => (Y.cell_smooth j).continuous) continuous_const
  rw [R.convex.closure_interior_eq_closure_of_nonempty_interior R.inside]
  exact subset_closure hx

def outerCell (r : ℝ) (j : Fin Y.A.count) (x : Plane) :=
  if Y.nearTip r j then 0 else Y.cell j x

lemma outerCell_smooth (r : ℝ) (j : Fin Y.A.count) : ContDiff ℝ ∞ (Y.outerCell r j) := by
  change ContDiff ℝ ∞ (fun x => Y.outerCell r j x)
  by_cases hj : Y.nearTip r j
  · simpa only [outerCell,if_pos hj] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Plane => (0:ℝ)))
  simpa only [outerCell,if_neg hj] using Y.cell_smooth j

lemma outerCell_support {j : Fin Y.A.count} {x : Plane} (he : Y.outerCell r j x ≠ 0) :
    ¬Y.nearTip r j ∧ x ∈ Y.A.supports j := by
  have hn' : ¬Y.nearTip r j := fun h => he (if_pos h)
  refine ⟨hn',subset_tsupport _ ?_⟩
  intro h
  exact he (by simp [outerCell,hn',cell,h])

lemma outerCell_field (r : ℝ) (x : Plane) :
    Y.exteriorField r x = ↑(∑ j, Y.outerCell r j x) := by
  rw [exteriorField,outsideSet,Finset.sum_filter,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Y.nearTip r j
  · simp [outerCell,h]
  simpa only [outerCell,if_pos h,if_neg h] using (Y.cell_value j x).2

theorem cutoff_of_masks (hε : 4 * Y.ε ≤ r) :
    ∃ b : CornerCutoff 6 r, ∀ x ∈ R.pts, b.far x = ∑ j, Y.outerCell r j x := by
  have hr : 0 < r := by linarith [Y.positive]
  obtain ⟨b⟩ := corner_cutoff 6 hr
  let u := fun x => ∑ j, Y.cell j x
  let v := fun x => ∑ j, Y.outerCell r j x
  have hu : ContDiff ℝ ∞ u := ContDiff.sum fun j _ => Y.cell_smooth j
  have hv : ContDiff ℝ ∞ v := ContDiff.sum fun j _ => Y.outerCell_smooth r j
  let B : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let w := fun x => B (u x)
  have hw : ContDiff ℝ ∞ w := B.contDiff.comp hu
  have hvu (x : Plane) : 0 ≤ v x ∧ v x ≤ u x := by
    have h (j) : 0 ≤ Y.outerCell r j x ∧ Y.outerCell r j x ≤ Y.cell j x := by
      unfold outerCell
      split <;> simp [(Y.cell_value j x).1.1]
    exact ⟨Finset.sum_nonneg fun j _ => (h j).1,Finset.sum_le_sum fun j _ => (h j).2⟩
  have hp (x : Plane) : 0 < u x + w x := by
    rcases ((hvu x).1.trans (hvu x).2).eq_or_lt with he | he
    · have hw' : w x = 1 := B.one_of_mem_closedBall (by
        rw [← he,Metric.mem_closedBall,dist_self]
        exact B.rIn_pos.le)
      rw [←he,hw']
      norm_num
    exact add_pos_of_pos_of_nonneg he B.nonneg
  refine ⟨⟨fun x => (v x + w x * b.far x) / (u x + w x),
    (hv.add (hw.mul b.smooth)).div (hu.add hw) (fun x => (hp x).ne'),?_,?_,?_⟩,?_⟩
  · intro x
    refine ⟨div_nonneg (add_nonneg (hvu x).1 (mul_nonneg B.nonneg (b.range x).1)) (hp x).le,
      (div_le_one (hp x)).mpr (add_le_add (hvu x).2 ?_)⟩
    exact mul_le_of_le_one_right B.nonneg (b.range x).2
  · intro x hx
    have hv' : v x = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_contra he
      obtain ⟨hj,hs⟩ := Y.outerCell_support he
      exact hx (Y.far_support hε hj hs)
    simp [hv',b.vanish x hx]
  · intro x hx
    have h : v x = u x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : Y.nearTip r j
      · have he : (Y.A.m j).f x = 0 := by
          by_contra hne
          exact hj x (subset_tsupport _ hne) hx
        simp [outerCell,hj,cell,he]
      exact if_neg hj
    simp only [b.plateau x hx,mul_one,h,div_self (hp x).ne']
  intro x hx
  have hu' : u x = 1 := Y.cell_partition hx
  have hw' : w x = 0 := B.zero_of_le_dist (by rw [hu'];norm_num [B,Real.dist_eq])
  change (v x + w x * b.far x) / (u x + w x) = v x
  simp [hu',hw']

end Mesh
end Polygon.Transfer.NormalForm.Sectors

