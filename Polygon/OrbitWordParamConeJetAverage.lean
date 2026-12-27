import Polygon.OrbitWordParamConeGainPeak

/-! # Spatial differentiation of weighted finite-interval averages -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab.Jet
open Real Filter Topology MeasureTheory Set 
open scoped ContDiff
variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    [CompleteSpace F] {U : Set X} {G : X → ℝ → F} {a b : ℝ} {f : ℝ → ℂ}

def avg (a b : ℝ) (G : X → ℝ → F) (f : ℝ → ℂ) (x : X) :=
  ∫ t in Ioc a b, f t • G x t

def first (G : X → ℝ → F) (x : X) (t : ℝ) : X →L[ℝ] F :=
  fderiv ℝ (Function.uncurry G) (x,t) ∘L ContinuousLinearMap.inl ℝ X ℝ

omit [FiniteDimensional ℝ X] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] [CompleteSpace F] in
lemma first_smooth {n : WithTop ℕ∞} {z : X × ℝ}
    (h : ContDiffAt ℝ (n+1) (Function.uncurry G) z) :
    ContDiffAt ℝ n (Function.uncurry (first G)) z :=
  h.fderiv_right_succ.clm_comp contDiffAt_const

omit [FiniteDimensional ℝ X] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] [CompleteSpace F] in
lemma first_eq {x : X} {t : ℝ} (h : ContDiffAt ℝ 1 (Function.uncurry G) (x,t)) :
    HasFDerivAt (fun y => G y t) (first G x t) x := by
  have hi : HasFDerivAt (fun y : X => (y,t)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp x hi

omit [FiniteDimensional ℝ X] [SMulCommClass ℝ ℂ F] [CompleteSpace F]
  [NormedSpace ℝ X] [NormedSpace ℝ F] in
lemma average_integrable {x : X} (h : ∀ t ∈ Icc a b, ContinuousAt (Function.uncurry G) (x,t))
    (hf : IntegrableOn f (Ioc a b)) :
    IntegrableOn (fun t => f t • G x t) (Ioc a b) := by
  have hc : ContinuousOn (G x) (Icc a b) := fun t ht =>
    ((h t ht).comp (f:=fun v => (x,v)) (by fun_prop)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.smul
    ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _)

omit [CompleteSpace F] in
lemma first_avg (ho : IsOpen U)
    (hG : ∀ z ∈ U ×ˢ Icc a b, ContDiffAt ℝ 1 (Function.uncurry G) z)
    (hf : IntegrableOn f (Ioc a b)) {x : X} (hx : x ∈ U) :
    HasFDerivAt (avg a b G f) (avg a b (first G) f x) x := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hc (y : X) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Icc a b) :=
    (hG (y,t) ⟨hy,ht⟩).continuousAt
  have hj : ∀ z ∈ U ×ˢ Icc a b, ContinuousAt (Function.uncurry (first G)) z := by
    intro z hz
    exact (first_smooth (n:=0) (by simpa using (hG z hz))).continuousAt
  have hk : ContinuousOn (Function.uncurry (first G)) (Metric.closedBall x r ×ˢ Icc a b) :=
    fun z hz => (hj z ⟨hsub hz.1,hz.2⟩).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall ..).prod isCompact_Icc).exists_bound_of_continuousOn hk

  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x t => f t • G x t) (F':=fun x t => f t • first G x t)
    (bound:=fun t => ‖f t‖*M) (μ:=volume.restrict (Ioc a b))
    (Metric.closedBall_mem_nhds x hr) ?_ (average_integrable (hc x hx) hf)
    (average_integrable (G:=first G) (fun t ht => hj (x,t) ⟨hx,ht⟩) hf).aestronglyMeasurable
    ?_ (hf.norm.mul_const M) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy using
      (average_integrable (hc y hy) hf).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
  exact (first_eq (hG (y,t) ⟨hsub hy,Ioc_subset_Icc_self ht⟩)).const_smul _

omit [CompleteSpace F] in
lemma avg_smooth_finite (ho : IsOpen U) (n : ℕ)
    (hG : ∀ z ∈ U ×ˢ Icc a b, ContDiffAt ℝ ((n:WithTop ℕ∞)+1) (Function.uncurry G) z)
    (hf : IntegrableOn f (Ioc a b)) :
    ContDiffOn ℝ n (avg a b G f) U := by
  induction n generalizing F with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at hG
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (first_avg ho hG hf hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    have hg (z) (hz : z ∈ U ×ˢ Icc a b) : ContDiffAt ℝ 1 (Function.uncurry G) z :=
      (hG z hz).of_le (by simp)
    refine ⟨fun _ hx => (first_avg ho hg hf hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    have hh (z) (hz : z ∈ U ×ˢ Icc a b) :
        ContDiffAt ℝ ((n:WithTop ℕ∞)+1) (Function.uncurry (first G)) z := by
      simpa only [Nat.cast_succ] using first_smooth (hG z hz)
    exact (ih hh).congr (fun _ hx => (first_avg ho hg hf hx).fderiv)

omit [FiniteDimensional ℝ X] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] [CompleteSpace F] in
lemma strip {x : X} (hG : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry G) (x,t))
    (n : ℕ) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧
      ∀ z ∈ V ×ˢ Icc a b, ContDiffAt ℝ n (Function.uncurry G) z := by
  let S := {z | ContDiffAt ℝ n (Function.uncurry G) z}
  have hs : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact ContDiffAt.eventually (show ContDiffAt ℝ n (Function.uncurry G) z from hz) (by simp)
  have ht : ({x} : Set X) ×ˢ Icc a b ⊆ S := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change y = x at hy
    subst y
    exact contDiffAt_infty.mp (hG _ ht) n
  obtain ⟨V,I,ho,_,hx,hi,hv⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hs ht
  exact ⟨V,ho.mem_nhds (hx rfl),ho,fun z hz => hv ⟨hz.1,hi hz.2⟩⟩

omit [CompleteSpace F] in
theorem avg_smooth {x : X}
    (hG : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry G) (x,t))
    (hf : IntegrableOn f (Ioc a b)) : ContDiffAt ℝ ∞ (avg a b G f) x := by
  rw [contDiffAt_infty]
  intro n
  obtain ⟨V,hV,ho,hv⟩ := strip hG (n+1)
  simp only [Nat.cast_succ] at hv
  exact (avg_smooth_finite ho n hv hf).contDiffAt hV

end Polygon.Transfer.NormalForm.Cone.Slab.Jet
