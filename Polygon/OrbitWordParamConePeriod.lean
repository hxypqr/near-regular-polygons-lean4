import Polygon.OrbitWordParamConePoisson

/-! # Period reduction of a scaled angular integral -/

noncomputable section
namespace Polygon.CornerRate.Angle.Geometric
open Real MeasureTheory Set Filter Topology Sommerfeld
variable {d k a : ℝ}

def index (x : ℝ) := ⌈(x-π)/(2*π)⌉
def cell (j : ℤ) := Ioc (-π + j*(2*π)) (π + j*(2*π))
def labels (a b : ℝ) := Finset.Icc (index a) (index b)

lemma monotone_index : Monotone index := by
  intro x y h
  exact Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))

lemma mem_cell (j : ℤ) (x : ℝ) : x ∈ cell j ↔ index x = j := by
  have h : 0 < 2 * π := by positivity
  rw [cell,mem_Ioc,index,Int.ceil_eq_iff,lt_div_iff₀ h,div_le_iff₀ h]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma partition {a b : ℝ} {F : ℝ → ℝ} (hF : IntegrableOn F (Ioc a b)) :
    (∫ x in Ioc a b, F x) =
      ∑ j ∈ labels a b, ∫ x in Ioc (-π) π, (Ioc a b).indicator F (x + j*(2*π)) := by
  classical
  have hsum : (Ioc a b).indicator F = fun x =>
      ∑ j ∈ labels a b, (cell j).indicator ((Ioc a b).indicator F) x := by
    funext x
    by_cases hx : x ∈ Ioc a b
    · have hi : index x ∈ labels a b :=
        Finset.mem_Icc.mpr ⟨monotone_index hx.1.le,monotone_index hx.2⟩
      rw [Finset.sum_eq_single_of_mem (index x) hi,indicator_of_mem ((mem_cell _ _).mpr rfl)]
      intro j _ hj
      exact indicator_of_notMem (mt (mem_cell j x).mp (Ne.symm hj)) _
    · rw [indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [indicator_apply]
      split_ifs <;> simp [hx]
  conv_lhs => rw [← integral_indicator measurableSet_Ioc,hsum]
  rw [integral_finsetSum _ (fun j _ => (hF.integrable_indicator measurableSet_Ioc).indicator
      (show MeasurableSet (cell j) from measurableSet_Ioc))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator (show MeasurableSet (cell j) from measurableSet_Ioc),cell,
    ← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    intervalIntegral.integral_comp_add_right ((Ioc a b).indicator F),
    intervalIntegral.integral_of_le (add_le_add_left (neg_le_self pi_pos.le) _)]


def shift (k B : ℝ) := Ioc (k*(-π) + -B) (k*π + -B)

def weight (k u B y : ℝ) := exp (u*cos ((y+B)/k))

def sample (k u B : ℝ) (j : ℤ) (x : ℝ) :=
  (shift k B).indicator (weight k u B) (x + j*(2*π))

lemma sample_bound (k u B : ℝ) (j : ℤ) (x : ℝ) : |sample k u B j x| ≤ exp |u| := by
  classical
  rw [sample,indicator_apply]
  split_ifs
  · rw [weight,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
  · exact (abs_zero).le.trans (exp_pos _).le

lemma sample_meas (k u B : ℝ) (j : ℤ) : Measurable (sample k u B j) := by
  have h : Continuous (weight k u B) := by unfold weight; fun_prop
  exact (h.measurable.indicator (show MeasurableSet (shift k B) from measurableSet_Ioc)).comp
    (show Measurable (fun x : ℝ => x + j*(2*π)) by fun_prop)

lemma sample_cont {B : ℝ} (hk : 0 < k) (u : ℝ) (j : ℤ)
    (hB : |(B+j*(2*π))/k| ≠ π) : ContinuousAt (sample k u B j) 0 := by
  let g (x : ℝ) := x + j*(2*π)
  have hc : Continuous g := by unfold g;fun_prop
  have hw : Continuous (weight k u B) := by unfold weight;fun_prop
  have hl : g 0 ≠ k*(-π) + -B := by
    intro h
    apply hB
    unfold g at h
    rw [show (B+j*(2*π))/k = -π from (div_eq_iff hk.ne').mpr (by linarith),abs_neg,abs_of_pos pi_pos]
  have hr : g 0 ≠ k*π + -B := by
    intro h
    apply hB
    unfold g at h
    rw [show (B+j*(2*π))/k = π from (div_eq_iff hk.ne').mpr (by linarith),abs_of_pos pi_pos]
  rcases lt_or_gt_of_ne hl with hx | hx
  · apply (show ContinuousAt (fun _ : ℝ => (0:ℝ)) 0 from continuousAt_const).congr
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hx)] with x h
    exact (indicator_of_notMem (show g x ∉ shift k B from fun p => not_lt.mpr h.le p.1) _).symm
  rcases lt_or_gt_of_ne hr with hy | hy
  · apply (hw.comp hc).continuousAt.congr
    filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds hx),
      hc.continuousAt.eventually (eventually_lt_nhds hy)] with x h h'
    exact (indicator_of_mem (show g x ∈ shift k B from ⟨h,h'.le⟩) _).symm
  · apply (show ContinuousAt (fun _ : ℝ => (0:ℝ)) 0 from continuousAt_const).congr
    filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds hy)] with x h
    exact (indicator_of_notMem (show g x ∉ shift k B from fun p => not_lt.mpr p.2 h) _).symm

end Polygon.CornerRate.Angle.Geometric
