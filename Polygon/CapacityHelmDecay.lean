import Polygon.CapacityHelmHalf

/-! Spectral representatives of arbitrary normalized weak eigenvectors,
including every orthogonal choice at a multiple eigenvalue, satisfy a
common linear decay estimate near the boundary. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Metric Tail.Physical
open scoped RealInnerProductSpace

variable {K : Body}

lemma Rows.square (D : Rows K) (x : Plane) :
    ‖embed K (D.row (1/2) x)‖^2 = killed K 1 x x := by
  have h := reproduces K _ (half_pos zero_lt_one) _ (half_pos zero_lt_one) x x
  rw [add_halves] at h
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← h]
  apply integral_congr_ae
  filter_upwards [D.represents _ (half_pos zero_lt_one) x] with z hz
  rw [Real.inner_apply,← hz]

lemma Rows.bound (D : Rows K) {x : Plane} (hx : x ∈ interior K.pts) :
    ‖embed K (D.row (1/2) x)‖ ≤ 1 ∧
    ∀ y ∉ interior K.pts, ‖embed K (D.row (1/2) x)‖ ≤ dist x y := by
  constructor
  · apply le_of_sq_le_sq _ zero_le_one
    rw [D.square,one_pow]
    refine (le_abs_self _).trans ((upper K zero_lt_one x x).trans ?_)
    rw [div_le_one (by positivity)]
    linarith [pi_gt_three]
  intro y hy
  apply le_of_sq_le_sq _ dist_nonneg
  rw [D.square]
  exact diagonal_distance hx hy

lemma Rows.row_coefficient (D : Rows K) {Λ : ℝ} (u : H K)
    (hw : ∀ w : H K, ⟪u,w⟫ = Λ * ⟪embed K u, embed K w⟫) :
    ∀ᵐ x ∂volume, embed K u x = exp (Λ/2) * ⟪embed K u,embed K (D.row (1/2) x)⟫ := by
  filter_upwards [D.toFlow.weakHeat u,D.toFlow.initial u] with x hd hi
  simp_rw [hw] at hd
  have he := exponential hd hi (half_pos zero_lt_one)
  rw [he,← mul_assoc,← exp_add,show Λ/2 + -(1/2)*Λ = 0 by ring,exp_zero,one_mul]

end Polygon.CornerRate.Kernel

namespace Polygon.Strict
open Set Filter Topology MeasureTheory Real Tail.Physical CornerRate.Kernel Capacity.Dirichlet
open scoped RealInnerProductSpace

theorem weak_decay {K : Body} {z : Pair} {Λ : ℝ} (hz : z ∈ H0 K)
    (hw : Weak K z Λ) :
    ∀ᵐ x ∂volume, |z.1 x| ≤ exp (Λ/2) * ‖z.1‖ ∧
      ∀ y ∉ interior K.pts, |z.1 x| ≤ exp (Λ/2) * ‖z.1‖ * dist x y := by
  let w : space K := ⟨z.2,z.1,hz⟩
  have he : inclusion K w = z.1 := inclusion_eq w hz
  have hm : w ∈ domain K K := by
    change (inclusion K w,z.2) ∈ H0 K
    rwa [he]
  let u : H K := ⟨w,hm⟩
  have h₁ : embed K u = z.1 := he
  have hu (v : H K) : ⟪u,v⟫ = Λ * ⟪embed K u, embed K v⟫ := by
    rw [h₁]
    exact hw (realize K v.val) v.property
  obtain ⟨D⟩ := evolution K
  have hh := D.rows.row_coefficient u hu
  rw [h₁] at hh
  filter_upwards [hh,vanish hz] with x hx hz'
  by_cases hi : x ∈ interior K.pts
  · have hc := abs_real_inner_le_norm z.1 (embed K (D.rows.row (1/2) x))
    have hl := D.rows.bound hi
    rw [hx,abs_mul,abs_of_pos (exp_pos _)]
    constructor
    · exact mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_of_le_one_right (norm_nonneg _) hl.1)) (exp_pos _).le
    intro y hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hc.trans (mul_le_mul_of_nonneg_left (hl.2 y hy) (norm_nonneg _))) (exp_pos _).le
  rw [hz' hi,abs_zero]
  exact ⟨by positivity,fun _ _ => by positivity⟩

end Polygon.Strict
