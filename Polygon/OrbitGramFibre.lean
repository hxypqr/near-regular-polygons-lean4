import Polygon.OrbitSpatialExactChart

/-! # Smooth parameter integrals on a compact integration domain -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal.Fibre
open Real Filter Topology MeasureTheory Set
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {K : Set T}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set X} {G : X → T → F}

def first (G : X → T → F) (z : X) (t : T) : X →L[ℝ] F :=
  fderiv ℝ (Function.uncurry G) (z,t) ∘L ContinuousLinearMap.inl ℝ X T

lemma first_smooth {z : X × T} (h : ContDiffAt ℝ ∞ (Function.uncurry G) z) :
    ContDiffAt ℝ ∞ (Function.uncurry (first G)) z :=
  (h.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_comp contDiffAt_const

lemma first_eq {z : X} {t : T} (h : ContDiffAt ℝ ∞ (Function.uncurry G) (z,t)) :
    HasFDerivAt (fun x => G x t) (first G z t) z := by
  have hi : HasFDerivAt (fun x : X => (x,t)) (ContinuousLinearMap.inl ℝ X T) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp z hi

variable [MeasureSpace T] [BorelSpace T] [IsLocallyFiniteMeasure (volume : Measure T)]
variable (hK : IsCompact K)
include hK

lemma family_int (hG : ∀ w ∈ U ×ˢ K, ContDiffAt ℝ ∞ (Function.uncurry G) w)
    {x : X} (hx : x ∈ U) : IntegrableOn (G x) K := by
  have hc : ContinuousOn (G x) K := by
    intro t ht
    exact ((hG (x,t) ⟨hx,ht⟩).continuousAt.comp
      (f:=fun t => (x,t)) (by fun_prop)).continuousWithinAt
  exact hc.integrableOn_compact hK

variable [FiniteDimensional ℝ X]

lemma first_integral (ho : IsOpen U)
    (hG : ∀ z ∈ U ×ˢ K, ContDiffAt ℝ ∞ (Function.uncurry G) z)
    {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ t in K, G z t)
      (∫ t in K, first G x t) x := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hf : ∀ z ∈ U ×ˢ K, ContDiffAt ℝ ∞ (Function.uncurry (first G)) z :=
    fun z hz => first_smooth (hG z hz)
  have hc : ContinuousOn (Function.uncurry (first G)) (Metric.closedBall x r ×ˢ K) :=
    fun z hz => (hf z ⟨hsub hz.1,hz.2⟩).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall ..).prod hK).exists_bound_of_continuousOn hc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F':=first G) (bound:=fun _ => C)
    (Metric.closedBall_mem_nhds x hr) ?_ (family_int hK hG hx) (family_int hK hf hx).aestronglyMeasurable ?_
    (integrableOn_const (hK.measure_lt_top.ne)) ?_
  · filter_upwards [ho.mem_nhds hx] with z hz using (family_int hK hG hz).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht z hz
    exact hC (z,t) ⟨hz,ht⟩
  filter_upwards [ae_restrict_mem hK.measurableSet] with t ht z hz
  exact first_eq (hG (z,t) ⟨hsub hz,ht⟩)

variable [CompleteSpace F]

theorem smooth_integral (ho : IsOpen U)
    (hG : ∀ z ∈ U ×ˢ K, ContDiffAt ℝ ∞ (Function.uncurry G) z) :
    ContDiffOn ℝ ∞ (fun z => ∫ t in K, G z t) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (first_integral hK ho hG hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun _ hx => (first_integral hK ho hG hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    exact (ih (G:=first G) (fun z hz => first_smooth (hG z hz))).congr
      (fun _ hx => (first_integral hK ho hG hx).fderiv)

end Polygon.Transfer.NormalForm.Sectors.Longitudinal.Fibre

