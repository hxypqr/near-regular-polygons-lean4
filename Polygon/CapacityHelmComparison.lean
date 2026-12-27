import Polygon.CapacityHelmMinimum
import Polygon.CapacityHelmBarrier

/-! A uniform linear lower bound in an interior tangent ball from the
ground mode on the smaller concentric ball. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped ContDiff

variable {f : Plane → ℝ} {m R : ℝ} {z : Plane}

lemma compare (hr : 0 < R) (hm : 0 < m)
    (hc : ContinuousOn f (closedBall z R))
    (hi : ∀ p ∈ ball z R, ContDiffAt ℝ 2 f p ∧ lap f p ≤ 0)
    (hn : ∀ p ∈ closedBall z R, 0 ≤ f p)
    (hl : ∀ p ∈ closedBall z (3*R/4), m ≤ f p) :
    ∀ q ∈ closedBall z R, barrier z (2/R^2) R m q ≤ f q := by
  let a := 2/R^2
  have ha : 0 < a := by unfold a; positivity
  let B := barrier z a R m
  have hB := barrier_diff z a R m
  obtain ⟨p,hp,hmin⟩ := (isCompact_closedBall z R).exists_isMinOn
    ⟨z,mem_closedBall_self hr.le⟩ (hc.sub hB.continuous.continuousOn)
  have hs : B p ≤ f p := by
    by_cases h : p ∈ closedBall z (3*R/4)
    · refine le_trans ?_ (hl _ h)
      have ht : profile z a p ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
      exact mul_le_of_le_one_right hm.le (le_trans (sub_le_self _ (exp_pos _).le) ht)
    by_cases hh : p ∈ ball z R
    · have hv : 3*R/4 < ‖p-z‖ := by simpa [mem_closedBall,dist_eq_norm] using h
      have hw : 0 < a*‖p-z‖^2-1 := by
        unfold a
        rw [sub_pos,div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < R^2)]
        nlinarith
      have hpos : 0 < lap B p := by
        unfold B
        rw [barrier_lap]
        exact mul_pos (mul_pos (mul_pos hm (exp_pos _)) (by positivity)) hw
      obtain ⟨h₁,h₂⟩ := hi p hh
      have h₃ : ContDiffAt ℝ 2 B p :=
        (hB.of_le (show 2 ≤ (∞ : WithTop ℕ∞) by decide)).contDiffAt
      have h₄ := lap_min (h₁.sub h₃) (hmin.isLocalMin (closedBall_mem_nhds_of_mem hh))
      change 0 ≤ lap (f-B) p at h₄
      rw [lap_sub_at h₁ h₃] at h₄
      linarith
    have he : ‖p-z‖ = R := by
      rw [← dist_eq_norm]
      exact le_antisymm (mem_closedBall.mp hp) (not_lt.mp hh)
    unfold B barrier profile
    rw [he,sub_self,mul_zero]
    exact hn p hp
  intro q hq
  exact sub_nonneg.mp (le_trans (sub_nonneg.mpr hs) (hmin hq))

lemma linear_lower (hr : 0 < R) (hm : 0 < m)
    (hc : ContinuousOn f (closedBall z R))
    (hi : ∀ p ∈ ball z R, ContDiffAt ℝ 2 f p ∧ lap f p ≤ 0)
    (hn : ∀ p ∈ closedBall z R, 0 ≤ f p)
    (hl : ∀ p ∈ closedBall z (3*R/4), m ≤ f p)
    {q : Plane} (hq : q ∈ closedBall z R) :
    m * exp (-2) / R * (R - dist q z) ≤ f q := by
  refine le_trans ?_ (compare hr hm hc hi hn hl q hq)
  let d := dist q z
  have hd : d ≤ R := mem_closedBall.mp hq
  have hd' : 0 ≤ d := dist_nonneg
  have hh : (R-d)/R ≤ 2 - 2/R^2*d^2 := by
    field_simp
    nlinarith
  have he : -(2/R^2)*R^2 = -2 := by field_simp
  have h := add_one_le_exp (2-2/R^2*d^2)
  unfold barrier profile
  rw [← dist_eq_norm,he]
  calc
    _ = m * (exp (-2) * ((R-d)/R)) := by unfold d; ring
    _ ≤ m * (exp (-2) * (exp (2-2/R^2*d^2)-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le) hm.le
    _ = _ := by rw [mul_sub,mul_one,← exp_add]; unfold d; ring_nf

end Polygon.Strict.Helm
