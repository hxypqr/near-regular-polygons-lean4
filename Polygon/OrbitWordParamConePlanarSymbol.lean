import Polygon.OrbitWordParamConePlanarProfile

/-! # A radial symbol with frequency-independent smooth coefficients -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Panel

abbrev Coeff := ℝ → ℝ → ℂ

def Smooth (b : ℝ) (u : Coeff) :=
  ∀ z ∈ Icc 0 b ×ˢ Ioi (0:ℝ), ContDiffAt ℝ ∞ (Function.uncurry u) z

def slope (u : Coeff) : Coeff := fun s => deriv (u s)

lemma Smooth.slope {u : Coeff} (hu : Smooth b u) : Smooth b (slope u) :=
  fun _ hz => partial_smooth (hu _ hz)

def radial (u v : Coeff) (ξ D t : ℝ) := (u t D + (ξ:ℂ)*v t D) * phase (ξ*t^2)

def radialInt (b : ℝ) (u v : Coeff) (ξ D : ℝ) := ∫ t in Ioc (0:ℝ) b, radial u v ξ D t

variable {u v : Coeff} {D ξ : ℝ}

lemma radial_cont (hu : Smooth b u) (hv : Smooth b v) (ξ : ℝ) :
    ContinuousOn (Function.uncurry (radial u v ξ)) (Ioi (0:ℝ) ×ˢ Icc 0 b) := by
  intro z hz
  have hc := (hu (z.2,z.1) ⟨hz.2,hz.1⟩).continuousAt.comp (f:=Prod.swap)
    continuous_swap.continuousAt
  have hd := (hv (z.2,z.1) ⟨hz.2,hz.1⟩).continuousAt.comp (f:=Prod.swap)
    continuous_swap.continuousAt
  have he : Continuous (fun z : ℝ × ℝ => phase (ξ*z.2^2)) := by unfold phase;fun_prop
  exact ((hc.add (continuousAt_const.mul hd)).mul he.continuousAt).continuousWithinAt

lemma radial_int (hu : Smooth b u) (hv : Smooth b v) (ξ : ℝ) (hD : 0 < D) :
    IntegrableOn (radial u v ξ D) (Ioc 0 b) := by
  have hc : ContinuousOn (radial u v ξ D) (Icc 0 b) :=
    (radial_cont hu hv ξ).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hD,ht⟩)
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma slope_at (hu : Smooth b u) {t : ℝ} (ht : t ∈ Icc 0 b) (hd : 0 < D) :
    HasDerivAt (u t) (slope u t D) D :=
  ((hu (t,D) ⟨ht,hd⟩).comp D (f:=fun x => (t,x))
    (by fun_prop)).differentiableAt (by simp) |>.hasDerivAt

lemma deriv_radialInt (hu : Smooth b u) (hv : Smooth b v) (ξ : ℝ) (hD : 0 < D) :
    deriv (radialInt b u v ξ) D = radialInt b (slope u) (slope v) ξ D := by
  have hs := Icc_mem_nhds (show D/2 < D from half_lt_self hD) (show D < 2*D by linarith)
  have hc := radial_cont hu.slope hv.slope ξ
  have hd : Icc (D/2) (2*D) ⊆ Ioi (0:ℝ) := fun _ hx => (half_pos hD).trans_le hx.1
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono hd (Subset.refl _)))
  have he : HasDerivAt (radialInt b u v ξ) (radialInt b (slope u) (slope v) ξ D) D := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=radial u v ξ) (F':=radial (slope u) (slope v) ξ) (bound:=fun _ => C) hs ?_
      (radial_int hu hv ξ hD) (radial_int hu.slope hv.slope ξ hD).aestronglyMeasurable ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_).2
    · filter_upwards [hs] with z hz using (radial_int hu hv ξ (hd hz)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      exact hC (z,t) ⟨hz,Ioc_subset_Icc_self ht⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have h₁ := slope_at hu (Ioc_subset_Icc_self ht) (hd hz)
    have h₂ := slope_at hv (Ioc_subset_Icc_self ht) (hd hz)
    exact (h₁.add (h₂.const_mul (ξ:ℂ))).mul_const _
  exact he.deriv

theorem radial_derivatives (hu : Smooth b u) (hv : Smooth b v) (j : ℕ) :
    ∃ g k : Coeff, Smooth b g ∧ Smooth b k ∧ ∀ (ξ D : ℝ), 0 < D →
      iteratedDeriv j (radialInt b u v ξ) D = radialInt b g k ξ D := by
  induction j with
  | zero => exact ⟨u,v,hu,hv,fun _ _ _ => by rw [iteratedDeriv_zero]⟩
  | succ j ih =>
    obtain ⟨g,k,hg,hk,he⟩ := ih
    refine ⟨slope g,slope k,hg.slope,hk.slope,fun ξ D hD => ?_⟩
    have hh : iteratedDeriv j (radialInt b u v ξ) =ᶠ[𝓝 D] radialInt b g k ξ := by
      filter_upwards [eventually_gt_nhds hD] with z hz using he ξ z hz
    rw [iteratedDeriv_succ,hh.deriv_eq,deriv_radialInt hg hk ξ hD]

end Slab.Panel


end Polygon.Transfer.NormalForm.Cone
