import Polygon.OrbitWordParamConeDirectRapid

/-! # Rapid decay of angular averages without differentiating a singular weight -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable (W : Slab)

def against (F : ℝ → ℂ) (h p T : ℝ) :=
  -(∫ t in W.lo..W.hi, F t * deriv (W.test h p T).φ t)

lemma against_blend {F : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc W.lo W.hi)) (h p T : ℝ) :
    (IntegrableOn (fun v => Front.weight v • W.against (F v) h p T) (Ioc 0 1)) ∧
    W.against (blend F) h p T =
      ∫ v in Ioc (0:ℝ) 1, Front.weight v • W.against (F v) h p T := by
  let J := W.test h p T
  let A (v t : ℝ) := -(F v t * deriv J.φ t)
  have ha : ContinuousOn (Function.uncurry A) (Set.Icc 0 1 ×ˢ Set.Icc W.lo W.hi) :=
    (hc.mul ((J.smooth.continuous_deriv le_rfl).comp continuous_snd).continuousOn).neg
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ha
  let G := fun v t => Front.weight v • A v t
  have hw : Integrable Front.weight (volume.restrict (Set.Ioc (0:ℝ) 1)) := Front.density.1
  have hd : Integrable (fun _ => B) (volume.restrict (Set.Ioc W.lo W.hi)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod
      (volume.restrict (Set.Ioc W.lo W.hi))) := by
    refine (hw.mul_prod hd).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      have hm : Measurable (fun p : ℝ × ℝ => Front.weight p.1) := by unfold Front.weight; fun_prop
      exact hm.aestronglyMeasurable.smul ((ha.mono (Set.prod_mono Set.Ioc_subset_Icc_self
        Set.Ioc_subset_Icc_self)).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc))
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    have h₀ : 0 ≤ Front.weight z.1 := by unfold Front.weight; positivity
    change ‖Front.weight z.1 • A z.1 z.2‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (hB z ⟨Set.Ioc_subset_Icc_self hz.1,
      Set.Ioc_subset_Icc_self hz.2⟩) h₀
  have he (v : ℝ) : (∫ t in Set.Ioc W.lo W.hi, G v t) =
      Front.weight v • W.against (F v) h p T := by
    unfold G A against
    rw [integral_smul,integral_neg,intervalIntegral.integral_of_le W.ordered]
  constructor
  · simp_rw [←he]
    exact hi.integral_prod_left
  simp_rw [←he]
  rw [integral_integral_swap hi,against,intervalIntegral.integral_of_le W.ordered,←integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [blend,←integral_mul_const,←integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  simp only [G,A,smul_neg,smul_mul_assoc,J]


theorem against_eq {F : ℝ → ℂ} (hf : ∀ t ∈ Icc W.lo W.hi, ContDiffAt ℝ ∞ F t)
    (h p T : ℝ) :
    W.against F h p T = W.integral (deriv F * W.χ) (p/h) T := by
  let J := W.test h p T
  have hg (t : ℝ) (ht : t ∈ uIcc W.lo W.hi) := hf t (by rwa [uIcc_of_le W.ordered] at ht)
  have hc : ContinuousOn (deriv F) (uIcc W.lo W.hi) :=
    fun t ht => (((hg t ht).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y:=(1:ℝ)))).continuousWithinAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=W.lo) (b:=W.hi)
    (fun t ht => ((hg t ht).differentiableAt (by simp)).hasDerivAt)
    (fun t _ => (J.smooth.differentiable (by simp) t).hasDerivAt)
    hc.intervalIntegrable ((J.smooth.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hl : J.φ W.lo = 0 := J.left
  have hr : J.φ W.hi = 0 := J.right
  rw [hl,hr,mul_zero,mul_zero,sub_zero,zero_sub] at he
  change -(∫ t in W.lo..W.hi, F t * deriv J.φ t) = _
  rw [he,neg_neg]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [J,test,Pi.mul_apply]
  ring

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}

theorem against_rapid (hS : IsCompact S) {G : Z → ℝ → ℂ}
    (hG : ∀ z ∈ S ×ˢ Icc W.lo W.hi, ContDiffAt ℝ ∞ (Function.uncurry G) z)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ h p T : ℝ, |p/h|^j * ‖W.against (G z) h p T‖ ≤ C := by
  let F := fun z => deriv (G z) * W.χ
  have hc : ∀ z ∈ S ×ˢ Icc W.lo W.hi, ContDiffAt ℝ ∞ (Function.uncurry F) z := by
    intro z hz
    exact (partial_smooth (hG z hz)).mul
      (W.smooth.contDiffAt.comp z (f:=Prod.snd) contDiff_snd.contDiffAt)
  have hv (t : ℝ) (hv : W.χ =ᶠ[𝓝 t] fun _ => 0) (z : Z) (_ : z ∈ S) :
      F z =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hv] with y hy
    rw [show F z y = deriv (G z) y * W.χ y from rfl,hy,mul_zero]
  obtain ⟨C,hC,h⟩ := W.rapid hS hc (hv _ W.left) (hv _ W.right) j
  refine ⟨C,hC,fun z hz u p T => ?_⟩
  have hh (t : ℝ) (ht : t ∈ Icc W.lo W.hi) : ContDiffAt ℝ ∞ (G z) t :=
    (hG (z,t) ⟨hz,ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)
  rw [W.against_eq hh]
  exact h z hz _ _

end Slab


end Polygon.Transfer.NormalForm.Cone
