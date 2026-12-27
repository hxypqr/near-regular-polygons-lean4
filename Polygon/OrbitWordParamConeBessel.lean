import Polygon.OrbitSectorPointwise
import Polygon.OrbitSectorRays

/-! # The two-point angular expansion for a general Dirichlet sector -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

def separation (δ u v : ℝ) (n : ℕ) :=
  exp (sqrt u * sqrt v - (u+v)/2) * coeff δ (sqrt u * sqrt v) n

lemma separated_component (hd : δ ∈ Ioo 0 π) (hu : 0 < u) (hv : 0 < v)
    (ha : a ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    component δ n u a v = separation δ u v n * basisFun n a := by
  rw [propagation.modes.off_diagonal hd hu n ha hv, profile, sq_sqrt hu.le,
    separation, coeff, show exp (-(u+v)/2) =
      exp (sqrt u * sqrt v - (u+v)/2) * exp (-(sqrt u * sqrt v)) by
        rw [← exp_add]; congr 1; ring]
  ring

set_option maxHeartbeats 700000 in
theorem full_series (hd : δ ∈ Ioo 0 π) (hu : 0 < u) (hv : 0 < v)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n => separation δ u v n * basisFun n a * basisFun n b)
      (circle δ u v a b) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hp := sub_pos.mpr hd.2
  have hx : eval δ v b ∈ cone δ :=
    point_mem hd ⟨mul_pos hp hb.1,mul_lt_of_lt_one_right hp hb.2⟩ hv
  have hc : ContinuousAt (circle δ u v a) b := by
    have he : circle δ u v a = fun b => kernel δ (1/2) (eval δ v b) (eval δ u a) :=
      funext fun b => symm hd _ _ _
    rw [he]
    exact (continuous_left hd ht hx (eval δ u a)).comp (eval_cont δ v).continuousAt
  have hi : Integrable (circle δ u v a) unit := by
    apply (integrable_const (μ:=unit) (1/(4*π*(1/2)))).mono'
      ((row hd (1/2) (eval δ u a)).comp (eval_cont δ v).measurable).aestronglyMeasurable
    filter_upwards with b
    change ‖kernel δ (1/2) _ _‖ ≤ _
    rw [Real.norm_of_nonneg (pos δ ht _ _)]
    exact uniform δ ht _ _
  have hs : Summable (fun n => separation δ u v n * basisFun n a) := by
    have h : Summable (separation δ u v) :=
      (coeff_sum hd (mul_pos (sqrt_pos.mpr hu) (sqrt_pos.mpr hv))).mul_left _
    apply Summable.of_norm_bounded (h.norm.mul_right (sqrt 2))
    intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (basis_bound n a) (norm_nonneg _)
  exact invert hi hc hb hs (separated_component hd hu hv ha)

open scoped Classical in
def besselHalf (δ : ℝ) (x y : Plane) : ℝ :=
  if x ∈ cone δ ∧ y ∈ cone δ then
    ∑' n, separation δ (‖x‖^2) (‖y‖^2) n *
      basisFun n (azimuth x/(π-δ)) * basisFun n (azimuth y/(π-δ))
  else 0

theorem besselHalf_eq (hd : δ ∈ Ioo 0 π) (x y : Plane) :
    besselHalf δ x y = kernel δ (1/2) x y := by
  unfold besselHalf
  split_ifs with h
  · obtain ⟨⟨a,u⟩,⟨ha,hu⟩,rfl⟩ := point_onto hd h.1
    obtain ⟨⟨b,v⟩,⟨hb,hv⟩,rfl⟩ := point_onto hd h.2
    change a ∈ Ioo 0 (π-δ) at ha
    change b ∈ Ioo 0 (π-δ) at hb
    change 0 < u at hu
    change 0 < v at hv
    have hp := sub_pos.mpr hd.2
    have hq := sub_lt_self π hd.1
    have hs := full_series hd hu hv
      (show a/(π-δ) ∈ Ioo (0:ℝ) 1 from ⟨div_pos ha.1 hp,(div_lt_one hp).mpr ha.2⟩)
      (show b/(π-δ) ∈ Ioo (0:ℝ) 1 from ⟨div_pos hb.1 hp,(div_lt_one hp).mpr hb.2⟩)
    rw [circle,eval,eval,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'] at hs
    simp only [point_norm _ hu.le,point_norm _ hv.le,
      point_azimuth ⟨ha.1.le,(ha.2.trans hq).le⟩ hu,point_azimuth ⟨hb.1.le,(hb.2.trans hq).le⟩ hv]
    exact hs.tsum_eq
  · by_cases hy : y ∈ cone δ
    · rw [symm hd,off _ _ _ _ (fun hx => h ⟨hx,hy⟩)]
    · rw [off _ _ _ _ hy]

end Polygon.CornerRate.Sector
