import Polygon.CapacityNormalize

/-! Local O(E) height and Lipschitz estimates in the physical
coordinates of a side. -/
noncomputable section
namespace Polygon.Capacity.Side
open Metric Filter
open scoped Topology

def Controlled (f : ℝ → ℝ) (r M : ℝ) : Prop :=
  (∀ x ∈ ball edge r, |f x| ≤ M) ∧
  ∀ x ∈ ball edge r, ∀ y ∈ ball edge r, |f x - f y| ≤ M * dist x y

theorem Graph.control {f : ℕ → ℝ → ℝ} {E : ℕ → ℝ}
    (H : Graph (normalized f E)) (he : ∀ i, 0 < E i) {r : ℝ} (hr : 0 < r) (hre : r < edge) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in atTop, Controlled (f i) r (M * E i) := by
  obtain ⟨R,hrR,hR⟩ := exists_between hre
  obtain ⟨C,hC⟩ := H.mass R (hr.trans hrR) hR
  let d := (R-r)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hrR)
  let L := (2*(C/(2*d))/d).toNNReal
  let M := max (C/(2*d)) (L:ℝ)
  have hm : (L:ℝ) ≤ M := le_max_right ..
  refine ⟨M,L.coe_nonneg.trans hm,?_⟩
  filter_upwards [hC] with i hi
  constructor
  · intro x hx
    have hh := hi.abs_bound hd ((mem_ball.mp hx).trans_le (by unfold d; linarith))
    rw [normalized,abs_div,abs_of_pos (he i)] at hh
    exact (div_le_iff₀ (he i)).mp (hh.trans (le_max_left ..))
  intro x hx y hy
  have hl : LipschitzOnWith L (normalized f E i) (ball edge r) := by
    convert hi.lipschitz hd using 2
    unfold d
    ring
  have hh := (hl.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hm dist_nonneg)
  rw [Real.dist_eq (normalized f E i x),normalized,normalized,← sub_div,abs_div,
    abs_of_pos (he i)] at hh
  rw [mul_right_comm M]
  exact (div_le_iff₀ (he i)).mp hh

end Polygon.Capacity.Side
