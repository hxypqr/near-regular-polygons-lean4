import Polygon.OrbitHexWaveSommerfeldTemporalEstimate

/-! The derivative of the full frequency phase along the diagonal
frequency direction is the excess total duration. The contribution
outside the shrinking total-duration interval is rapidly decreasing. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory

variable {ι : Type} [Fintype ι] {h t M : ℝ}

def tube (ι : Type) [Fintype ι] (h t : ℝ) :=
  {U : ι → ℝ | |(∑ i, U i) - (Fintype.card ι:ℝ)*t| ≤ (Fintype.card ι:ℝ)*√h}

lemma tube_measurable (ι : Type) [Fintype ι] (h t : ℝ) :
    MeasurableSet (tube ι h t) :=
  measurableSet_le (by fun_prop) measurable_const

lemma off_tube {U : ι → ℝ} (hu : U ∉ tube ι h t) : ∃ i, √h < |U i - t| := by
  by_contra! hs
  apply hu
  unfold tube
  simp only [mem_setOf_eq]
  have he : (∑ i, U i) - (Fintype.card ι:ℝ)*t = ∑ i, (U i - t) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i))

lemma off_product (j : ℕ) (hh : 0 < h) {U : ι → ℝ} (hu : U ∉ tube ι h t) :
    1 ≤ h^j * ∏ i, weight j h t (U i) := by
  obtain ⟨i,hi⟩ := off_tube hu
  refine (weight_large j hh hi).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_left (zero_le_one.trans (weight_one j hh t _))
    (Finset.one_le_prod (fun k _ => weight_one j hh t _))

theorem integral_error (hh : 0 < h) (q : ℕ) (F : ι → ℝ → ℂ)
    (hm : ∀ i, Measurable (F i))
    (he : ∀ i, let j := q+2*Fintype.card ι
      let g := fun u => weight j h t u * ‖F i u‖
      Integrable g ∧ (∫ u, g u) ≤ M / h^2) :
    ‖(∏ i, ∫ u, F i u) - ∫ U in tube ι h t, ∏ i, F i (U i)‖ ≤
      M^(Fintype.card ι) * h^q := by
  let j := q+2*Fintype.card ι
  let g (i : ι) (u : ℝ) := weight j h t u * ‖F i u‖
  let P (U : ι → ℝ) := ∏ i, F i (U i)
  let G (U : ι → ℝ) := ∏ i, g i (U i)
  have hi (i : ι) : Integrable (F i) := by
    exact (he i).1.mono' (hm i).aestronglyMeasurable
      (Eventually.of_forall (fun u => le_mul_of_one_le_left (norm_nonneg _) (weight_one j hh t u)))
  have hP : Integrable P := Integrable.fintype_prod (μ:=fun _ => volume) hi
  have hG : Integrable G := Integrable.fintype_prod (μ:=fun _ => volume) (f:=g) (fun i => (he i).1)
  have h₀ (i : ι) (u : ℝ) : 0 ≤ g i u :=
    mul_nonneg (zero_le_one.trans (weight_one j hh t u)) (norm_nonneg _)
  have hB : (∫ U, G U) ≤ (M/h^2)^(Fintype.card ι) := by
    unfold G
    rw [integral_fintype_prod_volume_eq_prod (E:=fun _ => ℝ) g]
    simpa only [Finset.prod_const,Finset.card_univ] using
      Finset.prod_le_prod (s:=Finset.univ) (f:=fun i => ∫ u, g i u)
        (g:=fun _ => M/h^2) (fun i _ => integral_nonneg (h₀ i)) (fun i _ => (he i).2)
  rw [← integral_fintype_prod_volume_eq_prod (E:=fun _ => ℝ) F]
  change ‖(∫ U, P U) - ∫ U in tube ι h t, P U‖ ≤ _
  rw [← integral_indicator (tube_measurable _ _ _),← integral_sub hP
    (hP.indicator (tube_measurable _ _ _))]
  refine (norm_integral_le_of_norm_le (hG.const_mul (h^j)) ?_).trans ?_
  · filter_upwards with U
    by_cases hu : U ∈ tube ι h t
    · rw [indicator_of_mem hu,sub_self,norm_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => h₀ _ _))
    rw [indicator_of_notMem hu,sub_zero]
    unfold P G g
    rw [norm_prod,Finset.prod_mul_distrib,← mul_assoc]
    exact le_mul_of_one_le_left (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      (off_product j hh hu)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ h^j)).trans_eq ?_
  unfold j
  rw [pow_add,div_pow,pow_mul]
  field_simp

end Polygon.Hexagon.Packet.Spectral.Temporal
