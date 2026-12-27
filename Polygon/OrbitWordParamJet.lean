import Polygon.OrbitWordParamSobolev

/-! # Finite jet control on a bounded set in the original normal variables -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped SchwartzMap ContDiff
open Metric

/-- Compact support and an upper bound on finitely many physical-coordinate derivatives. -/
structure Jet (R M : ℝ) (f : V m → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ closedBall 0 R
  bound : ∀ j ≤ order m, ∀ x ∈ closedBall (0:V m) R, ‖iteratedFDeriv ℝ j f x‖ ≤ M

variable {R M : ℝ} {f : V m → ℂ}

def coordinates (m : ℕ) : E m ≃L[ℝ] V m :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : I m => ℝ)

def dilated (m : ℕ) : E m ≃L[ℝ] V m := rescale.trans (coordinates m)

def radiusBound (m : ℕ) (R : ℝ) := ‖(dilated m).symm.toContinuousLinearMap‖ * R

def jetBound (m : ℕ) (M : ℝ) :=
  |M| * (1 + ‖(dilated m).toContinuousLinearMap‖)^(order m)

def sobolevBound (m : ℕ) (R M : ℝ) : ℝ :=
  volume.real (closedBall (0:E m) (radiusBound m R)) * jetBound m M

lemma sobolevBound_nonneg : 0 ≤ sobolevBound m R M :=
  mul_nonneg measureReal_nonneg (by unfold jetBound;positivity)

lemma Jet.compact (J : Jet R M f) : HasCompactSupport f :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure J.support

def Jet.symbol (J : Jet R M f) : 𝓢(E m, ℂ) :=
  (J.compact.comp_homeomorph (coordinates m).toHomeomorph).toSchwartzMap
    (J.smooth.comp (coordinates m).contDiff)

lemma Jet.pull_symbol (J : Jet R M f) : pull J.symbol = f := by
  funext y
  rfl

lemma Jet.scale (J : Jet R M f) : ⇑(scaled J.symbol) = f ∘ dilated m := rfl

theorem Jet.bound_everywhere (J : Jet R M f) {j : ℕ} (hj : j ≤ order m)
    (x : V m) : ‖iteratedFDeriv ℝ j f x‖ ≤ |M| := by
  by_cases hx : x ∈ closedBall (0:V m) R
  · exact (J.bound j hj x hx).trans (le_abs_self M)
  have he : iteratedFDeriv ℝ j f x = 0 :=
    Classical.byContradiction fun h => hx (J.support (support_iteratedFDeriv_subset j h))
  rw [he,norm_zero]
  exact abs_nonneg _

theorem Jet.scaled_bound (J : Jet R M f) {j : ℕ} (hj : j ≤ order m)
    (x : E m) : ‖iteratedFDeriv ℝ j (⇑(scaled J.symbol)) x‖ ≤ jetBound m M := by
  rw [J.scale]
  let e := (dilated m).toContinuousLinearMap
  change ‖iteratedFDeriv ℝ j (f ∘ e) x‖ ≤ _
  rw [e.iteratedFDeriv_comp_right J.smooth _ (i:=j) (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul (J.bound_everywhere hj _) ((pow_le_pow_left₀ (norm_nonneg e)
    (le_add_of_nonneg_left zero_le_one) j).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg e)) hj))
    (by positivity) (abs_nonneg _)

lemma Jet.scaled_support (J : Jet R M f) (j : ℕ) :
    Function.support (iteratedFDeriv ℝ j (⇑(scaled J.symbol))) ⊆
      closedBall (0:E m) (radiusBound m R) := by
  refine (support_iteratedFDeriv_subset j).trans ?_
  rw [J.scale]
  change tsupport (f ∘ (dilated m).toHomeomorph) ⊆ _
  rw [tsupport_comp_eq_preimage]
  intro x hx
  have he : (dilated m) x ∈ closedBall (0:V m) R := J.support hx
  rw [mem_closedBall,dist_zero_right] at he ⊢
  have hl := (dilated m).symm.toContinuousLinearMap.le_opNorm ((dilated m) x)
  rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem Jet.sobolev (J : Jet R M f) : Sobolev J.symbol (sobolevBound m R M) := by
  intro j hj
  let S := closedBall (0:E m) (radiusBound m R)
  have hi : Integrable (fun x => ‖iteratedFDeriv ℝ j (⇑(scaled J.symbol)) x‖) := by
    simpa only [pow_zero,one_mul] using
      (scaled J.symbol).integrable_pow_mul_iteratedFDeriv volume 0 j
  have hs : MeasurableSet S := measurableSet_closedBall
  have hS : volume S ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have he : Integrable (S.indicator (fun _ => jetBound m M)) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hS)
  refine (integral_mono hi he ?_).trans ?_
  · intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact J.scaled_bound hj x
    have hz : iteratedFDeriv ℝ j (⇑(scaled J.symbol)) x = 0 :=
      Classical.byContradiction fun h => hx (J.scaled_support j h)
    simpa only [Set.indicator_of_notMem hx,hz,norm_zero] using (le_refl (0:ℝ))
  · rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
    exact le_rfl

theorem Jet.major_le (J : Jet R M f) :
    major (fourierNormal J.symbol) ≤ fourierBound m (sobolevBound m R M) :=
  J.sobolev.major_le

end Polygon.Transfer.NormalForm
