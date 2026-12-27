import Mathlib

/-! # Smoothness by interpolation on arbitrary finite configurations

The coefficients need only be continuous as nodes coalesce. Doubling
the configuration differentiates a representation without taking any
derivative of its coefficients. -/
noncomputable section
namespace Polygon
namespace Transfer.Newton
open Real Filter Topology Finset Module Asymptotics
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Samples (f : E → F) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ (κ : Type) (_ : Fintype κ)
    (g : κ → E → F) (c : κ → (ι → E) → ℝ), (∀ j, ContDiffAt ℝ ∞ (g j) 0) ∧
      ∀ᶠ u in 𝓝 (0 : ι → E), (∀ j, ContinuousAt (c j) u) ∧
        ∀ i, f (u i) = ∑ j, c j u • g j (u i)

lemma varying {c : E → ℝ} {g : E → F} {x : E} (hc : ContinuousAt c x)
    (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y => c y • (g y - g x)) (c x • fderiv ℝ g x) x := by
  have hc' : (fun y => c y - c x) =o[𝓝 x] fun _ => (1:ℝ) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using hc.tendsto.sub_const (c x))
  have hd := (hc.tendsto.isBigO_one ℝ).smul_isLittleO
    (hasFDerivAt_iff_isLittleO.mp hg.hasFDerivAt)
  have he := hc'.smul_isBigO ((fderiv ℝ g x).isBigO_comp (fun y => y-x) (𝓝 x))
  rw [hasFDerivAt_iff_isLittleO]
  refine (hd.add he).congr' (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun _ => ?_)
  · simp only [_root_.smul_apply,sub_self,smul_zero,sub_zero]
    module
  · exact one_smul ℝ _

lemma Samples.diff {f : E → F} (h : Samples f) :
    (∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x) ∧ Samples (fderiv ℝ f) := by
  have hh (ι : Type) [Fintype ι] :
      ∃ (κ : Type) (_ : Fintype κ) (g : κ → E → F) (c : κ → (ι → E) → ℝ),
        (∀ j, ContDiffAt ℝ ∞ (g j) 0) ∧
        ∀ᶠ u in 𝓝 (0 : ι → E), (∀ j, ContinuousAt (c j) u) ∧
          ∀ i, HasFDerivAt f (∑ j, c j u • fderiv ℝ (g j) (u i)) (u i) := by
    obtain ⟨κ,hκ,g,c,hg,he⟩ := h (ι × Bool)
    let dup (u : ι → E) (i : ι × Bool) := u i.1
    have hdup : Continuous dup := continuous_pi fun i => continuous_apply i.1
    have hd : ∀ᶠ x in 𝓝 (0:E), ∀ j, DifferentiableAt ℝ (g j) x := by
      apply eventually_all.mpr
      intro j
      have hg' := (contDiffAt_infty.mp (hg j) 1).eventually (by simp)
      exact hg'.mono fun _ h' => h'.differentiableAt (by simp)
    refine ⟨κ,hκ,g,fun j => c j ∘ dup,hg,?_⟩
    have ht : ∀ᶠ u in 𝓝 (0:ι → E), ∀ i j, DifferentiableAt ℝ (g j) (u i) :=
      eventually_all.mpr fun i => ((continuous_apply i).tendsto (0 : ι → E)).eventually hd
    filter_upwards [(hdup.tendsto (0:ι → E)).eventually (eventually_eventually_nhds.mpr he),
      ht] with u hu hu'
    refine ⟨fun j => (hu.self_of_nhds.1 j).comp hdup.continuousAt,fun i => ?_⟩
    classical
    let a (y : E) (p : ι × Bool) := if p = (i,true) then y else u p.1
    have ha : Continuous a := by
      apply continuous_pi
      intro p
      by_cases h : p = (i,true) <;> simp [a,h] <;> fun_prop
    have ha' : a (u i) = dup u := by
      funext p
      by_cases h : p = (i,true) <;> simp [a,h,dup]
    have hc (j : κ) : ContinuousAt (c j ∘ a) (u i) :=
      ContinuousAt.comp (by rw [ha'];exact hu.self_of_nhds.1 j) ha.continuousAt
    have hm := (HasFDerivAt.sum (u := univ) (fun j _ => varying (hc j) (hu' i j))).const_add (f (u i))
    simp only [Function.comp_apply,ha'] at hm
    apply hm.congr_of_eventuallyEq
    filter_upwards [(ha.tendsto' (u i) _ ha').eventually hu] with y hy
    have h₀ := hy.2 (i,false)
    have h₁ := hy.2 (i,true)
    simp only [a,if_false,if_true,Prod.mk.injEq,Bool.false_eq_true,true_and] at h₀ h₁
    simp only [Finset.sum_apply,smul_sub,sum_sub_distrib,a,h₀,h₁]
    abel
  constructor
  · obtain ⟨κ,hκ,g,c,_,he⟩ := hh Unit
    have hu : Continuous (fun x : E => fun _ : Unit => x) := continuous_pi fun _ => continuous_id
    filter_upwards [(hu.tendsto 0).eventually he] with x hx
    exact (hx.2 ()).differentiableAt
  intro ι hι
  obtain ⟨κ,hκ,g,c,hg,he⟩ := hh ι
  exact ⟨κ,hκ,fun j => fderiv ℝ (g j),c,fun j => (hg j).fderiv_right (by simp),
    he.mono fun u hu => ⟨hu.1,fun i => (hu.2 i).fderiv⟩⟩

lemma Samples.order {f : E → F} (h : Samples f) (k : ℕ) : ContDiffAt ℝ (k:ℕ) f 0 := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,h.diff.1,fun x hx => (DifferentiableAt.continuousAt hx).continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_,⟨_,h.diff.1,fun _ hx => DifferentiableAt.hasFDerivAt hx⟩,ih h.diff.2⟩

end Transfer.Newton
end Polygon
