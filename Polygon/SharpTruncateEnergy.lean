import Polygon.SharpTruncateProject
import Polygon.SharpTruncateNorm

/-! # An inverse eigenvalue comparison for a corner cut
The constants in the capacity estimate are independent of the inner body.
Only a local bound on the outer body's eigenfunctions is used. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set
variable {P K : Body} (D : Basis P P P) {c : Plane} {h C b : ℝ}

def Cut (P K : Body) (c : Plane) (h : ℝ) : Prop :=
  K.pts ⊆ P.pts ∧ ∀ x ∈ interior P.pts, x ∉ K.pts → x ∈ closedBall c h

theorem estimate (hK : Cut P K c h)
    {f : Plane → ℝ} (hf : Test c h C f) (hh : 0 < h)
    (j : ℕ) (hu : ∀ᵐ x ∂volume, x ∈ closedBall c (2*h) → ‖D.modes.u j x‖ ≤ b) :
    (compare D hK.1).energy j ≤ 4*π*(eigen P j*h^2 + C^2) * b^2 := by
  obtain ⟨M⟩ := multiplier hf.smooth
  obtain ⟨hv,hw⟩ := hf.local_bound M hh _ hu
  refine (capacity_cut D hK.1 j hf.smooth M (fun x hi ho => hf.inside x (hK.2 x hi ho))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hv (eigen_pos P j).le) hw).trans_eq ?_)
  field_simp

def Decay (c : Plane) (ν : ℝ) : Prop :=
  ∀ j : ℕ, ∃ B : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᵐ x ∂volume,
    x ∈ closedBall c (2*h) → ‖D.modes.u j x‖ ≤ B*h^ν

theorem inverse_bound {ν : ℝ} (hd : Decay D c ν) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Body, Cut P K c h →
      (eigen P n)⁻¹ - (eigen K n)⁻¹ ≤ A*h^(2*ν) := by
  obtain ⟨C,_,hC⟩ := tests
  choose B hB using hd
  let S := Finset.range (n+1)
  let a := fun j => 4*π*(eigen P j+C^2)*(B j)^2/(eigen P j)^2
  refine ⟨∑ j ∈ S, a j, Finset.sum_nonneg (fun j _ => ?_), ?_⟩
  · have := eigen_pos P j
    unfold a
    positivity
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), S.eventually_all.mpr (fun j _ => hB j)]
    with h hh ht hm K hK
  change 0 < h at hh
  change h < 1 at ht
  obtain ⟨f,hf⟩ := hC c h hh
  refine (shift D hK.1 n).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := eigen_pos P j
  refine (div_le_div_of_nonneg_right (estimate D hK hf hh j (hm j hj))
    (sq_nonneg _)).trans ?_
  have hq : eigen P j*h^2 + C^2 ≤ eigen P j + C^2 :=
    add_le_add_left (mul_le_of_le_one_right hj'.le (pow_le_one₀ hh.le ht.le)) _
  unfold a
  rw [two_mul ν, Real.rpow_add hh, ←sq]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4*π))
      (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

end Polygon.Sharp.Truncate
