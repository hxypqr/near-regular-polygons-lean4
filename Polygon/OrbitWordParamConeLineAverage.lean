import Polygon.OrbitWordParamConeLineRoute

/-! # Translation averaging over a planar test patch -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice

def cut : ContDiffBump ((1:ℝ)/2) := ⟨1/8,1/4,by norm_num,by norm_num⟩

lemma cut_smooth : ContDiff ℝ ∞ (fun t => cut t) := cut.contDiff

lemma cut_flat (t : ℝ) (ht : t ∈ ({0,1} : Set ℝ)) :
    (fun s => cut s) =ᶠ[𝓝 t] fun _ => 0 := by
  have he : cut.rOut < dist t ((1:ℝ)/2) := by
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl <;> norm_num [cut,Real.dist_eq]
  have hc : Continuous (fun t => dist t ((1:ℝ)/2)) := by fun_prop
  filter_upwards [(hc.tendsto t).eventually (eventually_gt_nhds he)] with s hs
    using cut.zero_of_le_dist hs.le

def cutMass := ∫ t in Ioc (0:ℝ) 1, cut t

lemma mass_pos : 0 < cutMass := by
  have hc : IntegrableOn (fun t => cut t) (Ioc (0:ℝ) 1) :=
    (cut_smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hs : Icc ((3:ℝ)/8) (5/8) ⊆ Ioc (0:ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set (s:=Icc ((3:ℝ)/8) (5/8)) hc
    (ae_of_all _ fun _ => cut.nonneg) (Eventually.of_forall fun _ ht => hs ht))
  have he : (∫ t in Icc ((3:ℝ)/8) (5/8), cut t) =
      ∫ _ in Icc ((3:ℝ)/8) (5/8), (1:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply cut.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(1/8) ≤ _ ∧ _ ≤ 1/8
    constructor <;> linarith [ht.1,ht.2]
  rw [he,setIntegral_const,Real.volume_real_Icc]
  norm_num

variable {B : Set Plane} {v : Plane} {F : Plane → ℂ}

lemma translation (hB : IsCompact B)
    (hc : ContinuousOn (fun z : Plane × ℝ => F (translated z.1 v z.2)) (B ×ˢ Icc 0 1))
    (hs : ∀ t ∈ Ioc (0:ℝ) 1, ∀ y ∉ B, F (translated y v t) = 0) :
    (∫ y in B, ∫ t in (0:ℝ)..1, (cut t : ℂ) * F (translated y v t)) =
    (cutMass:ℂ) * (∫ y, F y) := by
  let G := fun y t => (cut t : ℂ) * F (translated y v t)
  have hg : ContinuousOn (Function.uncurry G) (B ×ˢ Icc 0 1) :=
    (Complex.continuous_ofReal.comp (cut_smooth.continuous.comp continuous_snd)).continuousOn.mul hc
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict B).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hg.integrableOn_compact (hB.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Subset.refl _) Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap (f:=G) hi,cutMass,← integral_complex_ofReal,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only [G]
  rw [integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B) (hs t ht)]
  exact congrArg (fun w : ℂ => (cut t:ℂ) * w)
    (integral_add_right_eq_self F ((t-1/2) • v))

lemma translated_bound (hB : IsCompact B)
    (hc : ContinuousOn (fun z : Plane × ℝ => F (translated z.1 v z.2)) (B ×ˢ Icc 0 1))
    (hs : ∀ t ∈ Ioc (0:ℝ) 1, ∀ y ∉ B, F (translated y v t) = 0)
    {C : ℝ}
    (he : ∀ y ∈ B, ‖∫ t in (0:ℝ)..1, (cut t : ℂ) * F (translated y v t)‖ ≤ C) :
    ‖∫ y, F y‖ ≤ C*volume.real B/cutMass := by
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB.measure_lt_top (μ:=volume)⟩
  rw [le_div_iff₀ mass_pos,mul_comm,← Real.norm_of_nonneg mass_pos.le,← Complex.norm_real,
    ← norm_mul,← translation hB hc hs]
  refine (norm_integral_le_of_norm_le_const
    (ae_restrict_of_forall_mem hB.measurableSet he)).trans_eq ?_
  simp [Measure.real]

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
