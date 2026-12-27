import Polygon.OrbitSquareSineComplete
import Polygon.CapacityArc

/-! The sine functions on the normalized arc form a Hilbert basis.
The compact interval estimates also give convergence in L¹. -/

noncomputable section
namespace Polygon.Capacity.Arc.Unit
open Real MeasureTheory Set Filter Topology Square.Sine
open scoped RealInnerProductSpace

abbrev μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
abbrev Space := Lp ℝ 2 μ

def e (n : ℕ) : Space := (wave_memLp (n+1)).toLp _

lemma e_ae (n : ℕ) : ⇑(e n) =ᵐ[μ] wave (n+1) := (wave_memLp (n+1)).coeFn_toLp

lemma inner_e (n : ℕ) (v : Space) : ⟪e n,v⟫ = ∫ t, v t * wave (n+1) t ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e_ae n] with t ht
  rw [Real.inner_apply, ht,mul_comm]

lemma e_pair (i j : ℕ) : ⟪e i,e j⟫ = if i = j then (1:ℝ)/2 else 0 := by
  rw [inner_e]
  have hh := Square.Sine.orthogonal (Nat.succ_pos j) (Nat.succ_pos i)
  simp only [Nat.succ.injEq, show j = i ↔ i = j from eq_comm] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [e_ae j] with t ht
  rw [ht]

def normed (n : ℕ) := √2 • e n

lemma normed_ortho : Orthonormal ℝ normed := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [normed,normed,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), e_pair]
  split <;> norm_num

lemma normed_dense : (Submodule.span ℝ (range normed))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μ).symm
  apply Square.Sine.complete ((Lp.memLp v).integrable (by norm_num))
  rintro (_|n) hn
  · omega
  have h := (Submodule.mem_orthogonal _ _).mp hv (normed n)
    (Submodule.subset_span (mem_range_self n))
  rw [normed, real_inner_smul_left,inner_e] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

def B : HilbertBasis ℕ ℝ Space :=
  HilbertBasis.mkOfOrthogonalEqBot normed_ortho normed_dense

theorem expansion (v : Space) : HasSum (fun n => (2 * ⟪e n,v⟫) • e n) v := by
  apply (B.hasSum_repr v).congr_fun
  intro n
  rw [HilbertBasis.repr_apply_apply,B,HilbertBasis.coe_mkOfOrthogonalEqBot,normed,
    real_inner_smul_left, smul_smul,mul_right_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def oneL : Space := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _

lemma l1_bound (v : Space) :
    ‖∫ t, ‖v t‖ ∂μ‖ ≤ ‖oneL‖ * ‖v‖ := by
  let a : Space := (Lp.memLp v).norm.toLp _
  have he : ⇑a =ᵐ[μ] fun t => ‖v t‖ := (Lp.memLp v).norm.coeFn_toLp
  have ha : ‖a‖ ≤ ‖v‖ := by
    rw [← one_mul ‖v‖]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he] with t ht
    simp [ht]
  have hi : (∫ t, ‖v t‖ ∂μ) = ⟪oneL,a⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have h1 : ⇑oneL =ᵐ[μ] fun _ => 1 :=
      (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp
    filter_upwards [he,h1] with t ht h1t
    rw [Real.inner_apply,ht,h1t,one_mul]
  rw [hi]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

end Polygon.Capacity.Arc.Unit
