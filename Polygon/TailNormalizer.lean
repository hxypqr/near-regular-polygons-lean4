import Polygon.TailDiagonalUnit
import Polygon.TailModulus

/-! Construct the normalizing operator at every complex point. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (R : Body) (b : HilbertBasis ℕ ℂ F)

theorem scale_exists (z : ℂ) : ∃ S : F ≃L[ℂ] F,
    ∀ i, S (b i) = (multiplier R z i:ℂ) • b i := by
  let c (i : ℕ) := (multiplier R z i:ℂ)
  have hc (i : ℕ) : ‖c i‖ ≤ 1 := by
    have hp := eigen_gt R i
    unfold c
    rw [Complex.norm_real,multiplier,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    rw [one_pow]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  obtain ⟨T,hT⟩ := diagonal_exists b c 1 zero_le_one hc
  have hn (i : ℕ) : c i ≠ 0 := by
    have hp := eigen_gt R i
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (div_pos hp (add_pos_of_pos_of_nonneg hp (norm_nonneg z)))).ne'
  have hb (i : ℕ) : ‖(c i)⁻¹‖ ≤ Real.sqrt (1+‖z‖/eigen R 0) := by
    unfold c
    rw [multiplier_eq,← Complex.ofReal_inv,inv_inv,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg _)
      (eigen_gt R 0) (eigen_ordered _ (Nat.zero_le _))) _)
  have hu := (diag_unit b (Real.sqrt_nonneg _) hn hb T hT).1
  let Y := Ring.inverse T
  have hl : Function.LeftInverse Y T := fun x =>
    congrArg (fun A : F →L[ℂ] F => A x) (Ring.inverse_mul_cancel T hu)
  have hr : Function.RightInverse Y T := fun x =>
    congrArg (fun A : F →L[ℂ] F => A x) (Ring.mul_inverse_cancel T hu)
  exact ⟨ContinuousLinearEquiv.equivOfInverse T Y hl hr,hT⟩

def normalizer (z : ℂ) := (scale_exists R b z).choose

lemma normalizer_eq (z : ℂ) (i : ℕ) :
    normalizer R b z (b i) = (multiplier R z i:ℂ) • b i :=
  (scale_exists R b z).choose_spec i

lemma normalizer_cont : Continuous (fun z => (normalizer R b z).toContinuousLinearMap) := by
  have hp := eigen_gt R 0
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε * eigen R 0, mul_pos hε hp, fun {w} hw => ?_⟩
  rw [dist_eq_norm]
  rw [dist_eq_norm] at hw
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hp).mpr hw)
  refine diagonal_norm b _ (by positivity) (fun i =>
    ⟨(↑(multiplier R w i - multiplier R z i):ℂ),?_,?_⟩)
  · rw [sub_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.coe_coe,
      normalizer_eq,normalizer_eq,Complex.ofReal_sub,sub_smul]
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact multiplier_lip R w z i

end Polygon.Tail
