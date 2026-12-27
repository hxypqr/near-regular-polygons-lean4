import Polygon.OrbitWordParamConePlanarSheets

/-! # Smooth parameter integrals on a compact interval -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Panel

abbrev X := ℝ × ℝ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set X} {G : X → ℝ → F}

def first (G : X → ℝ → F) (z : X) (t : ℝ) : X →L[ℝ] F :=
  fderiv ℝ (Function.uncurry G) (z,t) ∘L ContinuousLinearMap.inl ℝ X ℝ

lemma first_smooth {z : X × ℝ} (h : ContDiffAt ℝ ∞ (Function.uncurry G) z) :
    ContDiffAt ℝ ∞ (Function.uncurry (first G)) z :=
  (h.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_comp contDiffAt_const

lemma first_eq {z : X} {t : ℝ} (h : ContDiffAt ℝ ∞ (Function.uncurry G) (z,t)) :
    HasFDerivAt (fun x => G x t) (first G z t) z := by
  have hi : HasFDerivAt (fun x : X => (x,t)) (ContinuousLinearMap.inl ℝ X ℝ) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp z hi

lemma family_int (hG : ∀ w ∈ U ×ˢ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry G) w)
    {x : X} (hx : x ∈ U) : IntegrableOn (G x) (Ioc a b) := by
  have hc : ContinuousOn (G x) (Icc a b) := by
    intro t ht
    exact ((hG (x,t) ⟨hx,ht⟩).continuousAt.comp
      (f:=fun t => (x,t)) (by fun_prop)).continuousWithinAt
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma first_integral (ho : IsOpen U)
    (hG : ∀ z ∈ U ×ˢ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry G) z)
    {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ t in Ioc a b, G z t)
      (∫ t in Ioc a b, first G x t) x := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hf : ∀ z ∈ U ×ˢ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry (first G)) z :=
    fun z hz => first_smooth (hG z hz)
  have hc : ContinuousOn (Function.uncurry (first G)) (Metric.closedBall x r ×ˢ Icc a b) :=
    fun z hz => (hf z ⟨hsub hz.1,hz.2⟩).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall ..).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F':=first G) (bound:=fun _ => C)
    (Metric.closedBall_mem_nhds x hr) ?_ (family_int hG hx) (family_int hf hx).aestronglyMeasurable ?_
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
  · filter_upwards [ho.mem_nhds hx] with z hz using (family_int hG hz).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    exact hC (z,t) ⟨hz,Ioc_subset_Icc_self ht⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
  exact first_eq (hG (z,t) ⟨hsub hz,Ioc_subset_Icc_self ht⟩)

variable [CompleteSpace F]

theorem smooth_integral (ho : IsOpen U)
    (hG : ∀ z ∈ U ×ˢ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry G) z) :
    ContDiffOn ℝ ∞ (fun z => ∫ t in Ioc a b, G z t) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (first_integral ho hG hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun _ hx => (first_integral ho hG hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    exact (ih (G:=first G) (fun z hz => first_smooth (hG z hz))).congr
      (fun _ hx => (first_integral ho hG hx).fderiv)

end Slab.Panel


end Polygon.Transfer.NormalForm.Cone
