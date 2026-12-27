import Polygon.BridgeProductUpper

/-! # Splitting the kinetic energy into one and three dimensions -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Filter Topology Set Real MeasureTheory CornerRate CornerRate.Cameron
open scoped RealInnerProductSpace

abbrev Space := WithLp 2 (ℝ × Plane)
abbrev Ambient := WithLp 2 (Plane × Plane)
abbrev Pair := Plane × Plane

def horizontal : Pair →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ Plane Plane)

def transverse : Pair →L[ℝ] Space :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane).symm.toContinuousLinearMap.comp
    (((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ Plane Plane)).prod
      (ContinuousLinearMap.snd ℝ Plane Plane))

lemma square (p : Pair) :
    ‖horizontal p‖ ^ 2 + ‖transverse p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) p.1,
    Fin.sum_univ_two]
  exact (add_assoc _ _ _).symm

def position (p : DoublePath) (t : Time) : Pair := (loop p.1 t,loop p.2 t)

lemma position_continuous : Continuous (Function.uncurry position) := by
  have := loop_continuous
  unfold Function.uncurry position
  fun_prop

def path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Pair →L[ℝ] E) (p : DoublePath) : C(Time,E) :=
  ⟨fun t => L (position p t),L.continuous.comp (position_continuous.comp
    (continuous_const.prodMk continuous_id))⟩

lemma path_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Pair →L[ℝ] E) : Continuous (path L) :=
  ContinuousMap.continuous_of_continuous_uncurry (path L) (L.continuous.comp position_continuous)

lemma path_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Pair →L[ℝ] E) (p : DoublePath) (s : ℝ) : path L (s • p) = s • path L p := by
  ext t : 1
  change L (loop (s • p.1) t,loop (s • p.2) t) = s • L (position p t)
  rw [loop_scale,loop_scale,← map_smul]
  rfl

variable {p : DoublePath} {u v : ℝ → Plane}

private lemma lift_pair (hu : Lift (loop p.1) u) (hv : Lift (loop p.2) v) :
    IntervalIntegrable (fun x => (u x,v x)) volume 0 1 ∧
    ∀ t, position p t = ∫ x in (0:ℝ)..t.val, (u x,v x) := by
  have hi : IntervalIntegrable (fun x => (u x,v x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hu.velocity).prodMk
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hv.velocity)
  refine ⟨hi,?_⟩
  intro t
  have ht := hi.mono_set (c:=0) (d:=t.val)
    (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (by simp) t.property)
  apply Prod.ext
  · exact (hu.integral t).trans ((ContinuousLinearMap.fst ℝ Plane Plane).intervalIntegral_comp_comm ht)
  · exact (hv.integral t).trans ((ContinuousLinearMap.snd ℝ Plane Plane).intervalIntegral_comp_comm ht)

lemma lift_path (hu : Lift (loop p.1) u) (hv : Lift (loop p.2) v)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : Pair →L[ℝ] E) (hL : ∀ z, ‖L z‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2) :
    Lift (path L p) (fun x => L (u x,v x)) := by
  obtain ⟨hi,he⟩ := lift_pair hu hv
  have hl : IntervalIntegrable (fun x => L (u x,v x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    exact L.integrable_comp hi
  refine ⟨hl,?_,?_,?_⟩
  · refine (hu.energy.add hv.energy).mono_fun ?_ (Eventually.of_forall fun x => ?_)
    · rw [uIoc_of_le zero_le_one]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hl
      exact hl.aestronglyMeasurable.norm.pow 2
    · dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hL (u x,v x)
  · intro t
    have ht := hi.mono_set (c:=0) (d:=t.val)
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (by simp) t.property)
    exact (congrArg L (he t)).trans (L.intervalIntegral_comp_comm ht).symm
  · change L (loop p.1 finish,loop p.2 finish) = 0
    rw [loop_finish,loop_finish]
    exact L.map_zero

def split (p : DoublePath) := (path horizontal p,path transverse p)

theorem split_lift (hu : Lift (loop p.1) u) (hv : Lift (loop p.2) v) :
    ∃ f g, Lift (split p).1 f ∧ Lift (split p).2 g ∧
      Tent.action f + Tent.action g = Tent.action u + Tent.action v := by
  have h₁ := lift_path hu hv horizontal (fun z => (le_add_of_nonneg_right
    (sq_nonneg ‖transverse z‖)).trans_eq (square z))
  have h₂ := lift_path hu hv transverse (fun z => (le_add_of_nonneg_left
    (sq_nonneg ‖horizontal z‖)).trans_eq (square z))
  refine ⟨_,_,h₁,h₂,?_⟩
  unfold Tent.action
  rw [← add_div,← add_div,← intervalIntegral.integral_add h₁.energy h₂.energy,
    ← intervalIntegral.integral_add hu.energy hv.energy]
  exact congrArg (fun f : ℝ → ℝ => (∫ x in (0:ℝ)..1, f x)/4) (funext fun x => square (u x,v x))

end Polygon.Hinge.Tent.FourBridge
