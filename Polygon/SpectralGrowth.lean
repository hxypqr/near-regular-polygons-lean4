import Polygon.TrialBasis
import Polygon.Regular

/-! Direct Dirichlet growth and heat summability, independent of any heat
expansion. A disk window of radius 1/(4√t) captures at least half the
squared mass when the trial energy is bounded by t. -/
noncomputable section
namespace Polygon
open Strict MeasureTheory Real Metric Set Filter Topology

def spectralSlope (K : Body) := size 1 / (32 * area K)

lemma spectralSlope_pos (K : Body) : 0 < spectralSlope K :=
  div_pos (size_pos one_pos) (mul_pos (by norm_num) (area_pos K))

theorem trial_count {K : Body} {j : ℕ} {c t : ℝ} (h : admissible K j c) (ht : c < t) :
    spectralSlope K * (j+1 : ℝ) ≤ t := by
  have ht' := (admissible_nonneg h).trans_lt ht
  let r := √(1/(16*t))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^2 = 1/(16*t) := Real.sq_sqrt (by positivity)
  have hrt : 4*r^2*t = 1/4 := by rw [hr']; field_simp; ring
  obtain ⟨u,hu,ho,hc⟩ := trial_basis h
  have hlow (i : Fin (j+1)) :
      (size r)^2 / 2 ≤ ∫ x in K.pts, (window r (u i) x)^2 := by
    obtain ⟨hs,hm,hE⟩ := hc i
    have hw := weighted_windows (hu i) hs hr (by ring : (1/2 : ℝ)*(2*r) = r)
    rw [hm] at hw
    have hx : (1/2:ℝ)^2*1 + (2*r)^2 * Trials.energy (u i) ≤ 1/2 := by
      linarith only [hrt,mul_le_mul_of_nonneg_left (hE.trans ht.le) (sq_nonneg r)]
    linarith only [hw,mul_le_mul_of_nonneg_left hx (sq_nonneg (size r))]
  have hb := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlow i)).trans (bessel hu ho K r)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at hb
  have he : (j+1:ℝ)*size r ≤ 2*area K := by
    apply le_of_mul_le_mul_right _ (size_pos hr)
    unfold area
    linarith only [hb]
  rw [size_scale r hr,hr'] at he
  have ha := area_pos K
  unfold spectralSlope
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  field_simp at he
  linarith only [he]

theorem eigen_linear (K : Body) (j : ℕ) : spectralSlope K * (j+1 : ℝ) ≤ eigen K j := by
  apply le_csInf (show {c | admissible K j c}.Nonempty from Trials.exists_admissible K j)
  intro c hc
  by_contra! h
  obtain ⟨t,hct,ht⟩ := exists_between h
  exact (trial_count hc hct).not_gt ht

theorem first_positive (K : Body) : 0 < eigen K 0 := by
  simpa using lt_of_lt_of_le (spectralSlope_pos K)
    (by simpa using eigen_linear K 0 : spectralSlope K ≤ eigen K 0)

theorem heat_summable (K : Body) {t : ℝ} (ht : 0 < t) :
    Summable (fun j => exp (-t*eigen K j)) := by
  have hc := spectralSlope_pos K
  have hs := summable_geometric_of_lt_one (exp_pos (-t*spectralSlope K)).le
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hc))
  apply Summable.of_nonneg_of_le (fun j => (exp_pos _).le) _ hs
  intro j
  rw [← exp_nat_mul,exp_le_exp]
  have he : spectralSlope K * j ≤ eigen K j := by linarith [eigen_linear K j]
  linarith only [mul_le_mul_of_nonneg_left he ht.le]

theorem eigen_diverges (K : Body) : Tendsto (eigen K) atTop atTop :=
  unbounded_spectrum one_pos (heat_summable K one_pos)

def cutoff (K : Body) : ℕ → ℕ := (full_clusters one_pos (heat_summable K one_pos)).choose

theorem cutoff_cofinal (K : Body) : Tendsto (cutoff K) atTop atTop :=
  (full_clusters one_pos (heat_summable K one_pos)).choose_spec.1

theorem cutoff_iff (K : Body) (i j : ℕ) : j < cutoff K i ↔ eigen K j ≤ eigen K i :=
  (full_clusters one_pos (heat_summable K one_pos)).choose_spec.2 i j

end Polygon
