import Polygon.OrbitWordParamConeAway

/-! # A uniformly integrable angular variable in noncritical time tests -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable (W : Slab)
lemma against_density {F : ℝ → ℝ → ℂ} {f : ℝ → ℝ}
    (hmf : Measurable f) (hw : IntegrableOn f (Ioc (0:ℝ) a))
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 a ×ˢ Icc W.lo W.hi)) (h p T : ℝ) :
    (IntegrableOn (fun v => f v • W.against (F v) h p T) (Ioc 0 a)) ∧
    W.against (fun t => ∫ q in Ioc (0:ℝ) a, f q • F q t) h p T =
      ∫ v in Ioc (0:ℝ) a, f v • W.against (F v) h p T := by
  let J := W.test h p T
  let A (v t : ℝ) := -(F v t * deriv J.φ t)
  have ha : ContinuousOn (Function.uncurry A) (Set.Icc 0 a ×ˢ Set.Icc W.lo W.hi) :=
    (hc.mul ((J.smooth.continuous_deriv le_rfl).comp continuous_snd).continuousOn).neg
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ha
  let G := fun v t => f v • A v t
  have hd : Integrable (fun _ => B) (volume.restrict (Set.Ioc W.lo W.hi)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioc (0:ℝ) a)).prod
      (volume.restrict (Set.Ioc W.lo W.hi))) := by
    refine (hw.abs.mul_prod hd).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      have hm : Measurable (fun p : ℝ × ℝ => f p.1) := hmf.comp measurable_fst
      exact hm.aestronglyMeasurable.smul ((ha.mono (Set.prod_mono Set.Ioc_subset_Icc_self
        Set.Ioc_subset_Icc_self)).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc))
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    change ‖f z.1 • A z.1 z.2‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB z ⟨Set.Ioc_subset_Icc_self hz.1,
      Set.Ioc_subset_Icc_self hz.2⟩) (abs_nonneg _)
  have he (v : ℝ) : (∫ t in Set.Ioc W.lo W.hi, G v t) =
      f v • W.against (F v) h p T := by
    unfold G A against
    rw [integral_smul,integral_neg,intervalIntegral.integral_of_le W.ordered]
  constructor
  · simp_rw [←he]
    exact hi.integral_prod_left
  simp_rw [←he]
  rw [integral_integral_swap hi,against,intervalIntegral.integral_of_le W.ordered,←integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [←integral_mul_const,←integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  simp only [G,A,smul_neg,smul_mul_assoc,J]


lemma density_bound {F : ℝ → ℝ → ℂ} {f : ℝ → ℝ}
    (hmf : Measurable f) (hw : IntegrableOn f (Ioc (0:ℝ) a))
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 a ×ˢ Icc W.lo W.hi)) (h p T : ℝ)
    {C : ℝ} (hC : 0 ≤ C) {K : ℝ} (hb : (∫ q in Ioc (0:ℝ) a, |f q|) ≤ K)
    (j : ℕ) (he : ∀ q ∈ Icc (0:ℝ) a, |p/h|^j * ‖W.against (F q) h p T‖ ≤ C) :
    IntegrableOn (fun t => (∫ q in Ioc (0:ℝ) a, f q • F q t) *
      deriv (W.test h p T).φ t) (Ioc W.lo W.hi) ∧
    |p/h|^j * ‖W.against (fun t => ∫ q in Ioc (0:ℝ) a, f q • F q t) h p T‖ ≤ K*C := by
  have hw' : Integrable f (volume.restrict (Ioc (0:ℝ) a)) := hw
  constructor
  · let A := fun t q => f q • F q t
    have hi : Integrable (Function.uncurry A)
        ((volume.restrict (Ioc W.lo W.hi)).prod (volume.restrict (Ioc (0:ℝ) a))) := by
      obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
      have hd : Integrable (fun _ => B) (volume.restrict (Ioc W.lo W.hi)) :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      refine (hd.mul_prod hw'.abs).mono' ?_ ?_
      · rw [Measure.prod_restrict]
        have hm : Measurable (fun p : ℝ × ℝ => f p.2) := hmf.comp measurable_snd
        have hg : ContinuousOn (fun p : ℝ × ℝ => F p.2 p.1)
            (Ioc W.lo W.hi ×ˢ Ioc (0:ℝ) a) := hc.comp continuous_swap.continuousOn
              (fun _ h => ⟨Ioc_subset_Icc_self h.2,Ioc_subset_Icc_self h.1⟩)
        exact hm.aestronglyMeasurable.smul
          (hg.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc))
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
      change ‖f z.2 • F z.2 z.1‖ ≤ B * |f z.2|
      rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (hB (z.2,z.1) ⟨Ioc_subset_Icc_self hz.2,
        Ioc_subset_Icc_self hz.1⟩) (abs_nonneg _)
    have hd := (W.test h p T).smooth.continuous_deriv le_rfl
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hd.continuousOn (s:=Icc W.lo W.hi))
    exact hi.integral_prod_left.mul_bdd hd.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hB t (Ioc_subset_Icc_self ht))
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hC)
  rw [(W.against_density hmf hw hc h p T).2,←integral_mul_const,
    ←Real.norm_of_nonneg (by positivity : 0 ≤ |p/h|^j),←norm_smul,←integral_smul]
  apply norm_integral_le_of_norm_le (hw'.abs.mul_const C)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [norm_smul,norm_smul,Real.norm_eq_abs (f v),
    Real.norm_of_nonneg (by positivity : 0 ≤ |p/h|^j),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he _ (Ioc_subset_Icc_self hv)) (abs_nonneg _)

end Slab


end Polygon.Transfer.NormalForm.Cone
