import Polygon.StrictShift

/-! Local averaging and the L² compactness estimate. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

def disk (r : ℝ) : Set Plane := closedBall 0 r
def size (r : ℝ) : ℝ := volume.real (disk r)
def window (r : ℝ) (u : Plane → ℝ) (x : Plane) := ∫ h in disk r, u (x+h)

variable {K : Body} {u : Plane → ℝ} {r : ℝ}

lemma disk_compact (r : ℝ) : IsCompact (disk r) := isCompact_closedBall _ _

lemma size_pos (hr : 0 < r) : 0 < size r :=
  ENNReal.toReal_pos (measure_closedBall_pos volume (0:Plane) hr).ne' measure_closedBall_lt_top.ne

def probe (r : ℝ) (x : Plane) : Scalar :=
  indicatorConstLp 2 (measurableSet_closedBall (x:=x) (ε:=r)) measure_closedBall_lt_top.ne 1

lemma window_inner (hu : Trials.Smooth u) (r : ℝ) (x : Plane) :
    window r u x = inner ℝ (probe r x) (pair hu).1 := by
  unfold window probe
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  calc
    _ = ∫ h, (closedBall x r).indicator u (x+h) := by
      rw [← integral_indicator (show MeasurableSet (disk r) from measurableSet_closedBall)]
      apply integral_congr_ae
      filter_upwards with h
      simp [indicator,disk,mem_closedBall,dist_eq_norm]
    _ = ∫ y in closedBall x r, u y := by
      rw [integral_add_left_eq_self,integral_indicator measurableSet_closedBall]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (scalar_mem hu).coeFn_toLp] with y hy
      change u y = inner ℝ (1:ℝ) ((scalar_mem hu).toLp u y)
      rw [hy]
      simp

lemma window_integrable (hu : Trials.Smooth u) (K : Body) (r : ℝ) :
    IntegrableOn (window r u) K.pts := by
  have hc : Continuous (Function.uncurry (fun x h => u (x+h))) :=
    hu.cd.continuous.comp (continuous_fst.add continuous_snd)
  exact (compact_swap (μ:=volume) (ν:=volume) K.compact (disk_compact r) hc).integral_prod_left

lemma window_bound (hu : Trials.Smooth u) (r : ℝ) (x : Plane) :
    |window r u x| ≤ size r + Trials.mass u := by
  have hi : IntegrableOn (fun h => u (x+h)) (disk r) :=
    (hu.cd.continuous.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (disk_compact r)
  have h₁ : IntegrableOn (fun _ : Plane => (1:ℝ)) (disk r) :=
    integrableOn_const (disk_compact r).measure_ne_top
  have h₂ := hu.mass_int.comp_add_left x
  calc
    _ ≤ ∫ h in disk r, ‖u (x+h)‖ := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ h in disk r, (1:ℝ) + u (x+h)^2 := by
      apply integral_mono hi.norm (h₁.add h₂.integrableOn)
      intro h
      change ‖u (x+h)‖ ≤ 1 + u (x+h)^2
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u (x+h)+1)],by nlinarith [sq_nonneg (u (x+h)-1)]⟩
    _ ≤ size r + Trials.mass u := by
      rw [integral_add h₁ h₂.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
      apply add_le_add le_rfl
      refine (setIntegral_le_integral h₂ (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
      exact integral_add_left_eq_self (fun y => u y^2) x

lemma window_square_integrable (hu : Trials.Smooth u) (K : Body) (r : ℝ) :
    IntegrableOn (fun x => (window r u x)^2) K.pts := by
  letI : IsFiniteMeasure (volume.restrict K.pts) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact K.compact.measure_lt_top⟩
  refine Integrable.of_bound (((window_integrable hu K r).aestronglyMeasurable).pow 2)
    ((size r + Trials.mass u)^2) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (window_bound hu r x) 2

lemma weighted_average (hu : Trials.Smooth u) (hs : tsupport u ⊆ interior K.pts)
    {p q : ℝ} (hpq : p*q = r) :
    2 * (size r * Trials.mass u - ∫ x in K.pts, u x * window r u x) ≤
      size r * ((p^2 * Trials.mass u + q^2 * Trials.energy u)) := by
  let F := fun x h => u x * u (x+h)
  have hc : Continuous (Function.uncurry F) :=
    (hu.cd.continuous.comp continuous_fst).mul
      (hu.cd.continuous.comp (continuous_fst.add continuous_snd))
  have hi := compact_swap (μ:=volume) (ν:=volume) K.compact (disk_compact r) hc
  have hI : IntegrableOn (fun h => ∫ x in K.pts, F x h) (disk r) := hi.integral_prod_right
  have hM : IntegrableOn (fun _ : Plane => Trials.mass u) (disk r) :=
    integrableOn_const (disk_compact r).measure_ne_top
  have h : (∫ h in disk r, 2*(Trials.mass u - ∫ x in K.pts, F x h)) ≤
      ∫ _ in disk r, (p^2 * Trials.mass u + q^2 * Trials.energy u) := by
    apply setIntegral_mono_on ((hM.sub hI).const_mul _)
      (integrableOn_const (disk_compact r).measure_ne_top) measurableSet_closedBall
    intro h hh
    exact weighted_correlation hu hs hpq (by simpa [disk,mem_closedBall] using hh)
  rw [integral_const_mul, integral_sub hM hI, setIntegral_const, ← integral_integral_swap hi,
    setIntegral_const, smul_eq_mul, smul_eq_mul] at h
  simpa only [F,window,size,integral_const_mul] using h

theorem weighted_windows (hu : Trials.Smooth u) (hs : tsupport u ⊆ interior K.pts)
    {p q : ℝ} (hr : 0 < r) (hpq : p*q = r) :
    (size r)^2 * Trials.mass u ≤ (size r)^2 * ((p^2 * Trials.mass u + q^2 * Trials.energy u)) +
      ∫ x in K.pts, (window r u x)^2 := by
  have hm : IntegrableOn (fun y => u y^2) K.pts := hu.mass_int.integrableOn
  have hw := window_square_integrable hu K r
  have hc : Continuous (Function.uncurry (fun x h => u x * u (x+h))) :=
    (hu.cd.continuous.comp continuous_fst).mul
      (hu.cd.continuous.comp (continuous_fst.add continuous_snd))
  have hi := (compact_swap (μ:=volume) (ν:=volume) K.compact (disk_compact r) hc).integral_prod_left
  have huW : IntegrableOn (fun y => u y * window r u y) K.pts := by
    simpa only [IntegrableOn,window,Function.uncurry_apply_pair,integral_const_mul] using hi
  have h₁ : (∫ y in K.pts, (2*size r)*(u y * window r u y)) ≤
      ∫ y in K.pts, (size r)^2 * u y^2 + (window r u y)^2 := by
    apply integral_mono (huW.const_mul _) ((hm.const_mul _).add hw)
    intro y
    change (2*size r)*(u y * window r u y) ≤ (size r)^2 * u y^2 + (window r u y)^2
    linarith only [sq_nonneg (size r*u y - window r u y)]
  rw [integral_const_mul, integral_add (hm.const_mul _) hw,integral_const_mul,mass_on hs] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left (weighted_average hu hs hpq) (size_pos hr).le]

lemma averaged_correlation (hu : Trials.Smooth u) (hs : tsupport u ⊆ interior K.pts)
    (hr : 0 < r) :
    2 * (size r * Trials.mass u - ∫ x in K.pts, u x * window r u x) ≤
      size r * (r * (Trials.mass u + Trials.energy u)) := by
  simpa only [Real.sq_sqrt hr.le, mul_add] using
    weighted_average hu hs (Real.mul_self_sqrt hr.le)

theorem mass_by_windows (hu : Trials.Smooth u) (hs : tsupport u ⊆ interior K.pts)
    (hr : 0 < r) :
    (size r)^2 * Trials.mass u ≤ (size r)^2 * (r * (Trials.mass u + Trials.energy u)) +
      ∫ x in K.pts, (window r u x)^2 := by
  simpa only [Real.sq_sqrt hr.le, mul_add] using
    weighted_windows hu hs hr (Real.mul_self_sqrt hr.le)

end Polygon.Strict
