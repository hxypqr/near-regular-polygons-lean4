import Polygon.OrbitHexWaveSommerfeldRadialAverage

/-! Smooth radial averaging with all boundary terms eliminated. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Plane → E} {r : ℝ}

open scoped ContDiff
open Metric

theorem weighted (c : Plane) (hf : Integrable f)
    {w : ℝ → ℝ} (hw : Continuous w) (hk : HasCompactSupport w)
    (hm : (∫ u in Icc (-r) r, w u) = 1) :
    (∫ y, f y) = ∫ y : Plane, ∫ u in Icc (-r) r,
      (w u * (exp u)^2) • f (c + exp u • (y-c)) := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hw
  have hi := (integrable c hf r).bdd_smul (φ:=fun z => w z.1) M
    (hw.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun z => hM _)
  change Integrable (Function.uncurry fun u y => w u • ((exp u)^2 • f (c + exp u • (y-c))))
    ((volume.restrict (Icc (-r) r)).prod volume) at hi
  simp_rw [mul_smul]
  rw [← integral_integral_swap hi]
  have he (u : ℝ) : (∫ y : Plane, w u • ((exp u)^2 • f (c + exp u • (y-c)))) = w u • ∫ y, f y := by
    rw [integral_smul,change]
  simp_rw [he]
  rw [integral_smul_const,hm,one_smul]

def window (hr : 0 < r) : ContDiffBump (0:ℝ) :=
  ⟨r/4,r/2,by positivity,by linarith⟩

def weight (hr : 0 < r) : ℝ → ℝ := (window hr).normed volume

lemma smooth (hr : 0 < r) : ContDiff ℝ ∞ (weight hr) :=
  (window hr).contDiff_normed

lemma support_weight (hr : 0 < r) : tsupport (weight hr) ⊆ Ioo (-r) r := by
  rw [weight,ContDiffBump.tsupport_normed_eq]
  intro u hu
  have h : |u| ≤ r/2 := by simpa only [window,mem_closedBall,Real.dist_eq,sub_zero] using hu
  exact abs_lt.mp (h.trans_lt (half_lt_self hr))

lemma mass (hr : 0 < r) : (∫ u in Icc (-r) r, weight hr u) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (window hr).integral_normed
  exact fun u hu => by
    by_contra hn
    exact hu (Ioo_subset_Icc_self (support_weight hr (subset_tsupport _ hn)))

theorem smooth_average (c : Plane) (hr : 0 < r) (hf : Integrable f) :
    (∫ y, f y) = ∫ y : Plane, ∫ u in Icc (-r) r,
      (weight hr u * (exp u)^2) • f (c + exp u • (y-c)) :=
  weighted c hf (smooth hr).continuous (window hr).hasCompactSupport_normed (mass hr)

end Polygon.Transfer.NormalForm.Sectors.Radial

