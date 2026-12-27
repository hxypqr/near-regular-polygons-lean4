import Polygon.OrbitWordParamConeEulerDerivative

/-! # Euler differentiation removes Fourier powers without boundary terms -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Panel
variable {u v : Coeff} {D ξ : ℝ}

def boundary (u v : Coeff) (D ξ t : ℝ) :=
  (t:ℂ)/2 * radial u v ξ D t

lemma tangent_at (hu : Smooth b u) {t : ℝ} (ht : t ∈ Icc 0 b) (hd : 0 < D) :
    HasDerivAt (fun s => u s D) (tangent u t D) t :=
  ((hu (t,D) ⟨ht,hd⟩).comp t (f:=fun x => (x,D))
    (by fun_prop)).differentiableAt (by simp) |>.hasDerivAt

lemma boundary_deriv (hu : Smooth b u) (hv : Smooth b v) (hD : 0 < D)
    (ξ c t : ℝ) (ht : t ∈ Icc 0 b) :
    HasDerivAt (boundary u v D ξ)
      ((ξ:ℂ)*fKernel u v D ξ t - (c:ℂ)*radial u v ξ D t -
        radial (shift (-c-1/2) u) (shift (-c+1/2) v) ξ D t) t := by
  have hh := ((hasDerivAt_id' t).ofReal_comp.div_const 2).mul
    (((tangent_at hu ht hD).add ((tangent_at hv ht hD).const_mul (ξ:ℂ))).mul
      (quadratic_deriv ξ t))
  convert hh using 1 <;> first | rfl | (unfold fKernel radial shift quadratic;simp only [Pi.mul_apply,Pi.add_apply];push_cast;ring)

lemma euler (hb : 0 ≤ b) (hu : Smooth b u) (hv : Smooth b v)
    (hu₀ : Flat b u) (hv₀ : Flat b v) (hD : 0 < D) (ξ c : ℝ) :
    (ξ:ℂ)*(∫ t in Ioc (0:ℝ) b, fKernel u v D ξ t) - (c:ℂ)*radialInt b u v ξ D =
    radialInt b (shift (-c-1/2) u) (shift (-c+1/2) v) ξ D := by
  let G := fun t => (ξ:ℂ)*fKernel u v D ξ t - (c:ℂ)*radial u v ξ D t -
    radial (shift (-c-1/2) u) (shift (-c+1/2) v) ξ D t
  have hd (t) (ht : t ∈ uIcc (0:ℝ) b) : HasDerivAt (boundary u v D ξ) (G t) t :=
    boundary_deriv hu hv hD ξ c t ((uIcc_of_le hb) ▸ ht)
  have hg : ContinuousOn (fKernel u v D ξ) (Icc 0 b) :=
    (fKernel_cont (a:=ξ) (r:=ξ) hu hv hD).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨⟨le_rfl,le_rfl⟩,ht⟩)
  have hi : Integrable (fun t => (ξ:ℂ)*fKernel u v D ξ t)
      (volume.restrict (Ioc (0:ℝ) b)) :=
    ((hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul _
  have h₁ : Integrable (fun t => (c:ℂ)*radial u v ξ D t)
      (volume.restrict (Ioc (0:ℝ) b)) := (radial_int hu hv ξ hD).const_mul _
  have h₂ := radial_int (hu.shift (-c-1/2)) (hv.shift (-c+1/2)) ξ hD
  have he : IntervalIntegrable G volume 0 b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    ((hi.sub h₁).sub h₂)
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt hd he
  have h₃ : boundary u v D ξ 0 = 0 := by simp [boundary]
  have h₄ : boundary u v D ξ b = 0 := by
    have h₁ : u b D = 0 := (hu₀ D hD).eq_of_nhds
    have h₂ : v b D = 0 := (hv₀ D hD).eq_of_nhds
    simp [boundary,radial,h₁,h₂]
  have hsub : Integrable (fun t => (ξ:ℂ)*fKernel u v D ξ t - (c:ℂ)*radial u v ξ D t)
      (volume.restrict (Ioc (0:ℝ) b)) := hi.sub h₁
  unfold G at hk
  rw [intervalIntegral.integral_of_le hb,integral_sub hsub h₂,integral_sub hi h₁,
    integral_const_mul,integral_const_mul,h₃,h₄,sub_zero] at hk
  exact sub_eq_zero.mp hk

end Slab.Panel


end Polygon.Transfer.NormalForm.Cone
