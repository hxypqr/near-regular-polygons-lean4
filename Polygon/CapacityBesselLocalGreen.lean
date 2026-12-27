import Polygon.StrictGreen

/-! Green's formula with a locally C² function against a test
supported in its regularity set. No extension of the function
past the open set is needed. -/

noncomputable section
namespace Polygon.Strict.Local
open Set MeasureTheory Filter
open scoped Topology

variable {U : Set Plane} {f g : Plane → ℝ}

lemma test_mul (hf : ∀ p ∈ U, ContinuousAt f p) (hg : Trials.Smooth g)
    (hs : tsupport g ⊆ U) : Integrable (fun p => f p * g p) := by
  have hc : Continuous (f * g) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ tsupport g
    · exact (hf p (hs hp)).mul hg.cd.continuous.continuousAt
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
      simp [hq]
  exact hc.integrable_of_hasCompactSupport hg.cp.mul_left

lemma supp_D (hs : tsupport g ⊆ U) (i : Fin 2) : tsupport (D i g) ⊆ U :=
  (tsupport_comp_subset (g := fun L : Plane →L[ℝ] ℝ => L (axis i)) (by simp)
    (fderiv ℝ g)).trans ((tsupport_fderiv_subset ℝ).trans hs)

lemma supp_lap (hs : tsupport g ⊆ U) : tsupport (lap g) ⊆ U :=
  (tsupport_add _ _).trans (union_subset (supp_D (supp_D hs 0) 0) (supp_D (supp_D hs 1) 1))

lemma diff_D (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f p) (i : Fin 2) :
    ∀ p ∈ U, ContDiffAt ℝ 1 (D i f) p := fun p hp =>
  ((hf p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

lemma cont_D (hf : ∀ p ∈ U, ContDiffAt ℝ 1 f p) (i : Fin 2) :
    ∀ p ∈ U, ContinuousAt (D i f) p := fun p hp =>
  (((hf p hp).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt

lemma cont_lap (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f p) :
    ∀ p ∈ U, ContinuousAt (lap f) p := fun p hp =>
  (cont_D (diff_D hf 0) 0 p hp).add (cont_D (diff_D hf 1) 1 p hp)

lemma parts (hf : ∀ p ∈ U, ContDiffAt ℝ 1 f p) (hg : Trials.Smooth g)
    (hs : tsupport g ⊆ U) (i : Fin 2) :
    (∫ p, f p * D i g p) = - ∫ p, D i f p * g p := by
  have hc := fun p hp => (hf p hp).continuousAt
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (test_mul (cont_D hf i) hg hs)
    (test_mul hc (D_smooth hg i) (supp_D hs i))
    (test_mul hc hg hs)
    (fun p hp => (hf p (hs hp)).differentiableAt (by simp))
    (fun p _ => hg.cd.differentiable (by simp) p)

theorem green (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f p) (hg : Trials.Smooth g)
    (hs : tsupport g ⊆ U) :
    (∫ p, f p * lap g p) = ∫ p, lap f p * g p := by
  have hc := fun p hp => (hf p hp).continuousAt
  have h₁ : ∀ p ∈ U, ContDiffAt ℝ 1 f p := fun p hp => (hf p hp).of_le (by norm_num)
  have ha i := test_mul hc (D_smooth (D_smooth hg i) i) (supp_D (supp_D hs i) i)
  have hb i := test_mul (cont_D (diff_D hf i) i) hg hs
  simp only [lap,Pi.add_apply,mul_add,add_mul]
  rw [integral_add (ha 0) (ha 1), integral_add (hb 0) (hb 1)]
  rw [parts h₁ (D_smooth hg 0) (supp_D hs 0),parts (diff_D hf 0) hg hs,neg_neg,
    parts h₁ (D_smooth hg 1) (supp_D hs 1),parts (diff_D hf 1) hg hs,neg_neg]

end Polygon.Strict.Local
