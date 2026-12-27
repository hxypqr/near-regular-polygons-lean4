import Polygon.Bump

/-!
# The zero-extension space for first Dirichlet eigenfunctions

A pair consists of the function and its gradient on the whole plane.
The Dirichlet space is the closure, in the product of the two L² spaces,
of the pairs associated to test functions supported inside the body.
-/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal

abbrev Scalar := Lp ℝ 2 (volume : Measure Plane)
abbrev Vector := Lp Plane 2 (volume : Measure Plane)
abbrev Pair := Scalar × Vector

def grad (u : Plane → ℝ) (y : Plane) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ u y)

lemma grad_norm (u : Plane → ℝ) (y : Plane) : ‖grad u y‖ = ‖fderiv ℝ u y‖ :=
  (InnerProductSpace.toDual ℝ Plane).symm.norm_map _

variable {u v : Plane → ℝ}

lemma scalar_mem (hu : Trials.Smooth u) : MemLp u 2 volume :=
  hu.cd.continuous.memLp_of_hasCompactSupport hu.cp

lemma vector_mem (hu : Trials.Smooth u) : MemLp (grad u) 2 volume := by
  have hc : Continuous (grad u) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hu.cd.continuous_fderiv (by simp))
  exact hc.memLp_of_hasCompactSupport ((hu.cp.fderiv ℝ).comp_left
    (g:=(InnerProductSpace.toDual ℝ Plane).symm) (by simp))

def pair (hu : Trials.Smooth u) : Pair :=
  ⟨(scalar_mem hu).toLp u,(vector_mem hu).toLp (grad u)⟩

lemma pair_mass (hu : Trials.Smooth u) : ‖(pair hu).1‖^2 = Trials.mass u := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalar_mem hu).coeFn_toLp] with y hy
  change inner ℝ ((scalar_mem hu).toLp u y) ((scalar_mem hu).toLp u y) = u y ^ 2
  rw [hy,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

lemma pair_energy (hu : Trials.Smooth u) : ‖(pair hu).2‖^2 = Trials.energy u := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(vector_mem hu).coeFn_toLp] with y hy
  change inner ℝ ((vector_mem hu).toLp _ y) ((vector_mem hu).toLp _ y) = _
  rw [hy,real_inner_self_eq_norm_sq,grad_norm]

lemma pair_add (hu : Trials.Smooth u) (hv : Trials.Smooth v)
    (hw : Trials.Smooth (u+v)) : pair hw = pair hu + pair hv := by
  apply Prod.ext
  · exact (scalar_mem hu).toLp_add (scalar_mem hv)
  · apply Lp.ext
    refine (vector_mem hw).coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_
      (Lp.coeFn_add ((vector_mem hu).toLp _) ((vector_mem hv).toLp _)).symm
    filter_upwards [(vector_mem hu).coeFn_toLp,(vector_mem hv).coeFn_toLp] with y h₁ h₂
    rw [Pi.add_apply,h₁,h₂,grad,
      fderiv_add (hu.cd.differentiable (by simp) y) (hv.cd.differentiable (by simp) y)]
    exact map_add _ _ _

lemma pair_smul (hu : Trials.Smooth u) (a : ℝ) :
    pair (hu.scale a) = a • pair hu := by
  apply Prod.ext
  · exact (scalar_mem hu).toLp_const_smul a
  · apply Lp.ext
    refine (vector_mem (hu.scale a)).coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_
      (Lp.coeFn_smul a ((vector_mem hu).toLp _)).symm
    filter_upwards [(vector_mem hu).coeFn_toLp] with y hy
    rw [Pi.smul_apply,hy,grad,fderiv_const_smul (hu.cd.differentiable (by simp) y)]
    simp [grad]

def tests (K : Body) : Submodule ℝ Pair where
  carrier := {z | ∃ (u : Plane → ℝ) (hu : Trials.Smooth u),
    tsupport u ⊆ interior K.pts ∧ pair hu = z}
  zero_mem' := by
    have h₀ : Trials.Smooth (0 : Plane → ℝ) :=
      ⟨contDiff_const, by simp [HasCompactSupport, tsupport]⟩
    refine ⟨0,h₀,by simp [tsupport],?_⟩
    simpa using pair_smul h₀ 0
  add_mem' := by
    rintro _ _ ⟨u,hu,hs,rfl⟩ ⟨v,hv,ht,rfl⟩
    have hw : Trials.Smooth (u+v) := ⟨hu.cd.add hv.cd, hu.cp.add hv.cp⟩
    exact ⟨_,hw,(tsupport_add u v).trans (union_subset hs ht),pair_add hu hv hw⟩
  smul_mem' := by
    rintro a _ ⟨u,hu,hs,rfl⟩
    exact ⟨_,hu.scale a,(tsupport_smul_subset_right (fun _ => a) u).trans hs,pair_smul hu a⟩

def H0 (K : Body) := (tests K).topologicalClosure

theorem extend {P K : Body} (h : P.pts ⊆ K.pts) : H0 P ≤ H0 K := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨u,hu,hs,rfl⟩
  exact ⟨u,hu,hs.trans (interior_mono h),rfl⟩

end Polygon.Strict
