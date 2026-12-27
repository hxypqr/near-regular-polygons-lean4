import Polygon.OrbitWordParamFamily

/-! # Smooth dependence on the parameters for continuous local inverse branches -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The parameter is left unchanged by the joint map. Its derivative is
invertible as soon as the derivative in the fiber is invertible. -/
lemma full_invertible {f : X → Y → Y} {x : X} {y : Y}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,y))
    (hd : (fderiv ℝ (f x) y).det ≠ 0) :
    ∃ e : (X × Y) ≃L[ℝ] (X × Y), HasFDerivAt
      (fun z : X × Y => (z.1,f z.1 z.2)) (e : (X × Y) →L[ℝ] (X × Y)) (x,y) := by
  let L := fderiv ℝ (Function.uncurry f) (x,y)
  let D := (ContinuousLinearMap.fst ℝ X Y).prod L
  have hL : HasFDerivAt (Function.uncurry f) L (x,y) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hslice : HasFDerivAt (f x) (L.comp (ContinuousLinearMap.inr ℝ X Y)) y :=
    hL.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  have he (v : Y) : L (0,v) = fderiv ℝ (f x) y v := by rw [hslice.fderiv];rfl
  have hu : IsUnit (LinearMap.det (fderiv ℝ (f x) y).toLinearMap) :=
    isUnit_iff_ne_zero.mpr hd
  have hi : Function.Injective D := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have hac : a = c := congrArg Prod.fst h
    subst c
    have hbd : L (a,b) = L (a,d) := congrArg Prod.snd h
    have h' : fderiv ℝ (f x) y (b-d) = 0 := by
      rw [← he,show ((0:X),b-d) = (a,b)-(a,d) by simp,map_sub,hbd,sub_self]
    have hb : b-d = 0 := by
      apply (LinearMap.equivOfIsUnitDet hu).injective
      rw [map_zero,LinearMap.equivOfIsUnitDet_apply]
      exact h'
    rw [sub_eq_zero.mp hb]
  let e := (LinearEquiv.ofInjectiveEndo D.toLinearMap hi).toContinuousLinearEquiv
  exact ⟨e,hasFDerivAt_fst.prodMk hL⟩

theorem inverse_smooth {f g : X → Y → Y} {x : X} {y : Y}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,g x y))
    (hd : (fderiv ℝ (f x) (g x y)).det ≠ 0)
    (hg : ContinuousAt (Function.uncurry g) (x,y))
    (he : ∀ᶠ z in 𝓝 (x,y), f z.1 (g z.1 z.2) = z.2) :
    ContDiffAt ℝ ∞ (Function.uncurry g) (x,y) ∧ (fderiv ℝ (g x) y).det ≠ 0 := by
  let F := fun z : X × Y => (z.1,f z.1 z.2)
  let G := fun z : X × Y => (z.1,g z.1 z.2)
  have hF : ContDiffAt ℝ ∞ F (G (x,y)) := contDiffAt_fst.prodMk hf
  have hG : ContinuousAt G (x,y) := continuousAt_fst.prodMk hg
  have hFG : ∀ᶠ z in 𝓝 (x,y), F (G z) = z :=
    he.mono fun _ h => Prod.ext rfl h
  obtain ⟨e,hD⟩ := full_invertible hf hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let I := hF.localInverse hD hn
  have hI : ContDiffAt ℝ ∞ I (x,y) := by
    have h := hF.to_localInverse hD hn
    rw [hFG.self_of_nhds] at h
    exact h
  have hv : ∀ᶠ z in 𝓝 (G (x,y)), I (F z) = z :=
    (hF.hasStrictFDerivAt' hD hn).eventually_left_inverse
  have hi : G =ᶠ[𝓝 (x,y)] I := by
    filter_upwards [hG.eventually hv,hFG] with z hz hz'
    rwa [hz',eq_comm] at hz
  have hs : ContDiffAt ℝ ∞ (Function.uncurry g) (x,y) :=
    contDiffAt_snd.comp _ (hI.congr_of_eventuallyEq hi)
  refine ⟨hs,?_⟩
  have hg' : ContDiffAt ℝ ∞ (g x) y :=
    hs.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hf' : ContDiffAt ℝ ∞ (f x) (g x y) :=
    hf.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hc : Tendsto (fun t : Y => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hi' : f x ∘ g x =ᶠ[𝓝 y] id := hc.eventually he
  have heq := (((hf'.differentiableAt hn).hasFDerivAt).comp y
    (hg'.differentiableAt hn).hasFDerivAt).unique ((hasFDerivAt_id y).congr_of_eventuallyEq hi')
  have hem : (fderiv ℝ (f x) (g x y)).toLinearMap.comp (fderiv ℝ (g x) y).toLinearMap =
      LinearMap.id := congrArg ContinuousLinearMap.toLinearMap heq
  have hdet := congrArg LinearMap.det hem
  rw [LinearMap.det_comp,LinearMap.det_id] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

end Polygon.Transfer.NormalForm
