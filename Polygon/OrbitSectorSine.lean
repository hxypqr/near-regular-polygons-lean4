import Polygon.OrbitSquareSineComplete

/-! # Parseval on the normalized angular variable of the sector -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Square.Sine Submodule
open scoped RealInnerProductSpace

abbrev unit : Measure ℝ := volume.restrict (Ioo 0 1)
abbrev Angular := MeasureTheory.Lp ℝ 2 unit

def basisFun (n : ℕ) (a : ℝ) := sqrt 2 * wave (n+1) a

lemma basis_cont (n : ℕ) : Continuous (basisFun n) :=
  continuous_const.mul (wave_cont _)

lemma basis_bound (n : ℕ) (a : ℝ) : ‖basisFun n a‖ ≤ sqrt 2 := by
  rw [basisFun,norm_mul,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (wave_bound _ _)

lemma basis_lp (n : ℕ) : MemLp (basisFun n) 2 unit :=
  MemLp.of_bound (basis_cont n).aestronglyMeasurable _ (Eventually.of_forall (basis_bound n))

def vector (n : ℕ) : Angular := (basis_lp n).toLp _

lemma vector_eq (n : ℕ) : ⇑(vector n) =ᵐ[unit] basisFun n :=
  (basis_lp n).coeFn_toLp

lemma vector_pair (n : ℕ) (f : Angular) :
    ⟪vector n, f⟫ = sqrt 2 * ∫ a, f a * wave (n+1) a ∂unit := by
  rw [L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [vector_eq n] with a ha
  rw [Real.inner_apply,ha,basisFun]
  ring

lemma ortho : Orthonormal ℝ vector := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [vector_pair]
  have he : (∫ a, vector j a * wave (i+1) a ∂unit) =
      sqrt 2 * ∫ a, wave (j+1) a * wave (i+1) a ∂unit := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [vector_eq j] with a ha
    rw [ha,basisFun,mul_assoc]
  rw [he,← mul_assoc,mul_self_sqrt (by norm_num),orthogonal (Nat.succ_pos j) (Nat.succ_pos i)]
  split_ifs <;> norm_num <;> omega

lemma total : (Submodule.span ℝ (Set.range vector))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro v hv
  change v = 0
  apply Lp.ext
  refine EventuallyEq.trans (complete ((Lp.memLp v).integrable (by norm_num)) ?_)
    (Lp.coeFn_zero ℝ 2 unit).symm
  rintro (_|n) hn
  · omega
  have h := (mem_orthogonal _ _).mp hv (vector n) (subset_span (Set.mem_range_self n))
  rw [vector_pair] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

def basis : HilbertBasis ℕ ℝ Angular := HilbertBasis.mkOfOrthogonalEqBot ortho total

lemma basis_apply (n : ℕ) : basis n = vector n := by
  rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem parseval {f : ℝ → ℝ} (hf : MemLp f 2 unit) :
    HasSum (fun n : ℕ => (∫ a, basisFun n a * f a ∂unit)^2)
      (∫ a, f a * f a ∂unit) := by
  let u := hf.toLp f
  have hu : ⇑u =ᵐ[unit] f := hf.coeFn_toLp
  have he : ⟪u,u⟫ = ∫ a, f a * f a ∂unit := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with a ha
    rw [Real.inner_apply,ha]
  rw [← he]
  apply (basis.hasSum_inner_mul_inner u u).congr_fun
  intro n
  have hp : ⟪vector n,u⟫ = ∫ a, basisFun n a * f a ∂unit := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,vector_eq n] with a ha he
    rw [Real.inner_apply,ha,he,mul_comm]
  rw [basis_apply,real_inner_comm (vector n) u,hp,sq]

end CornerRate.Sector
end Polygon
