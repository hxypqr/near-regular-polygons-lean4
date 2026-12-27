import Polygon.OrbitWordParamConeEulerFlat

/-! # The exact derivative with respect to the Fourier frequency -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Panel
variable {u v : Coeff} {D ξ : ℝ}

def fKernel (u v : Coeff) (D ξ t : ℝ) :=
  v t D * quadratic ξ t +
    (u t D + (ξ:ℂ)*v t D) * (quadratic ξ t * ((t:ℂ)^2*Complex.I))

lemma fKernel_cont (hu : Smooth b u) (hv : Smooth b v) (hD : 0 < D) :
    ContinuousOn (Function.uncurry (fKernel u v D)) (Icc a r ×ˢ Icc 0 b) := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => u z.2 D) (Icc a r ×ˢ Icc 0 b) :=
    (hu.locus hD).comp continuous_snd.continuousOn (fun _ h => h.2)
  have hd : ContinuousOn (fun z : ℝ × ℝ => v z.2 D) (Icc a r ×ˢ Icc 0 b) :=
    (hv.locus hD).comp continuous_snd.continuousOn (fun _ h => h.2)
  have he : Continuous (fun y : ℝ × ℝ => quadratic y.1 y.2) := by unfold quadratic phase;fun_prop
  have hg : Continuous (fun y : ℝ × ℝ => (y.1:ℂ)) := by fun_prop
  have hh : Continuous (fun y : ℝ × ℝ => (y.2:ℂ)^2*Complex.I) := by fun_prop
  exact (hd.mul he.continuousOn).add ((hc.add (hg.continuousOn.mul hd)).mul
    (he.continuousOn.mul hh.continuousOn))

lemma fKernel_deriv (u v : Coeff) (D ξ t : ℝ) :
    HasDerivAt (fun q => radial u v q D t) (fKernel u v D ξ t) ξ := by
  have hh : HasDerivAt (fun q => quadratic q t)
      (quadratic ξ t * ((t:ℂ)^2*Complex.I)) ξ := by
    have h := (((hasDerivAt_id' ξ).mul_const (t^2)).ofReal_comp.mul_const Complex.I).cexp
    simpa [quadratic,phase] using! h
  have ht : HasDerivAt (fun q : ℝ => u t D + (q:ℂ)*v t D) (v t D) ξ := by
    simpa using! (((hasDerivAt_id' ξ).ofReal_comp.mul_const (v t D)).const_add (u t D))
  exact ht.mul hh

lemma radial_frequency (hu : Smooth b u) (hv : Smooth b v) (hD : 0 < D) (ξ : ℝ) :
    HasDerivAt (fun q => radialInt b u v q D) (∫ t in Ioc (0:ℝ) b, fKernel u v D ξ t) ξ := by
  have hc := fKernel_cont (a:=ξ-1) (r:=ξ+1) hu hv hD
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hs := Icc_mem_nhds (show ξ-1 < ξ by linarith) (show ξ < ξ+1 by linarith)
  have hg : ContinuousOn (fKernel u v D ξ) (Icc 0 b) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨⟨by linarith,by linarith⟩,ht⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F':=fKernel u v D)
    (F:=fun q => radial u v q D) (bound:=fun _ => C) hs
    (Eventually.of_forall fun q => (radial_int hu hv q hD).aestronglyMeasurable)
    (radial_int hu hv ξ hD) ((hg.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).aestronglyMeasurable ?_ (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun t q _ => fKernel_deriv u v D q t)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht q hq
  exact hC (q,t) ⟨hq,Ioc_subset_Icc_self ht⟩

end Slab.Panel


end Polygon.Transfer.NormalForm.Cone
