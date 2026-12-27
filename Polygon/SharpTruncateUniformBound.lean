import Polygon.SharpTruncateModes

/-! # Uniform eigenfunction bounds at arbitrary heat times -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open Set Tail.Physical CornerRate.Kernel
open scoped RealInnerProductSpace

def cost (t : ℝ) := √(1/(4*π*(t+t)))

lemma cost_pos {t : ℝ} (ht : 0 < t) : 0 < cost t := by unfold cost; positivity

lemma row_bound {P : Body} (D : Rows P) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖embed P (D.row t x)‖ ≤ cost t := by
  have hh : ‖embed P (D.row t x)‖^2 = killed P (t+t) x x := by
    have h := reproduces P _ ht _ ht x x
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← h]
    apply integral_congr_ae
    filter_upwards [D.represents _ ht x] with z hz
    rw [Real.inner_apply,← hz]
  rw [cost,Real.le_sqrt (norm_nonneg _) (by positivity),hh]
  exact (le_abs_self _).trans (upper P (add_pos ht ht) x x)

open Strict in
lemma mode_sup {K : Body} {z : Strict.Pair} {Λ : ℝ} (hz : z ∈ Strict.H0 K)
    (hw : Strict.Weak K z Λ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume, |z.1 x| ≤ cost t * exp (t*Λ) * ‖z.1‖ := by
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
  have hh : ∀ᵐ x ∂volume, embed K u x =
      exp (t*Λ) * ⟪embed K u,embed K (D.rows.row t x)⟫ := by
    filter_upwards [D.rows.toFlow.weakHeat u,D.rows.toFlow.initial u] with x hd hi
    simp_rw [hu] at hd
    have he := exponential hd hi ht
    rw [he,← mul_assoc,← exp_add,show t*Λ + -t*Λ = 0 by ring,exp_zero,one_mul]
  rw [h₁] at hh
  filter_upwards [hh] with x hx
  rw [hx,abs_mul,abs_of_pos (exp_pos _)]
  have hc := abs_real_inner_le_norm z.1 (embed K (D.rows.row t x))
  refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left
    (row_bound D.rows ht x) (norm_nonneg _))) (exp_pos _).le).trans_eq ?_
  ring

end Polygon.Sharp.Truncate

