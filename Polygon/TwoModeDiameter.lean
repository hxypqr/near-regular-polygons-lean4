import Polygon.TwoModeSine
import Polygon.TwoModePacking
import Polygon.TwoModeAverageWidth
import Polygon.TrialBasis
import Polygon.FiniteCompact
import Polygon.Simplicity

/-! # The two-eigenvalue diameter bound

We work throughout with smooth compactly supported tests. Approximating the
first variational level and the Rayleigh quotient of the half wave separately
avoids a regularity assumption on a ground state at a nonsmooth boundary. -/
noncomputable section
namespace Polygon
open Set Filter Metric Real Topology Trials

namespace Trials

lemma diameter_direction {x y : Plane} (h : 0 < dist x y) :
    ∃ v : Plane, ‖v‖ = 1 ∧ height x v y = dist x y := by
  rw [dist_comm,dist_eq_norm] at h ⊢
  refine ⟨‖y-x‖⁻¹ • (y-x),?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖y-x‖⁻¹),inv_mul_cancel₀ h.ne']
  rw [height,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ h.ne']

theorem chord_trial (K : Body) {x y : Plane} (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hd : 0 < dist x y) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    eigen K 1 ≤ eigen K 0 / (1-s)^2 + π^2 / (s^2 * dist x y ^ 2) := by
  obtain ⟨v,hv,he⟩ := diameter_direction hd
  have hp := sub_pos.mpr hs'
  let l := s * dist x y / (1-s)
  have hl : 0 < l := by unfold l; positivity
  have hr : (1-s)*l = s*dist x y := by unfold l; field_simp
  have ht : eigen K 1 * (1-s)^2 ≤ eigen K 0 + π^2/l^2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := exists_lt_of_csInf_lt
      (show {c | admissible K 0 c}.Nonempty from Trials.exists_admissible K 0)
      (show eigen K 0 < eigen K 0 + ε/2 from lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨u,hu,_,hu'⟩ := Strict.trial_basis hb
    obtain ⟨hin,hm,hE⟩ := hu' 0
    obtain ⟨φ,hdφ,hcφ,hiφ,hmφ,heφ⟩ := sine_test hl
      (lt_add_of_pos_right (π^2/l^2) (half_pos hε))
    obtain ⟨a,w,hw,huw,hsw,hmw,hew⟩ := localize_slab x v hv hdφ hcφ hiφ hmφ heφ
      (hu 0) (by rw [hm]; exact zero_lt_one)
    have hh := two_copies K x y hx hy v hv he hs hs' hr hw (huw.trans hin) hsw hmw hew
    refine ((le_div_iff₀ (sq_pos_of_pos hp)).mp hh).trans ?_
    rw [hm,div_one]
    linarith only [hE,hb']
  refine ((le_div_iff₀ (sq_pos_of_pos hp)).mpr ht).trans_eq ?_
  unfold l
  field_simp

end Trials

set_option maxHeartbeats 850000 in
/-- The estimate of the compactness lemma, valid even before choosing the
reference polygon. Lean indices 0 and 1 denote the first two eigenvalues. -/
theorem two_mode_diameter (K : Body) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    (eigen K 1 - eigen K 0 / (1-s)^2) * diam K.pts ^ 2 ≤ π^2 / s^2 := by
  let A := eigen K 1 - eigen K 0 / (1-s)^2
  let B := π^2 / s^2
  have hb : 0 ≤ B := by unfold B; positivity
  change A * diam K.pts ^ 2 ≤ B
  rcases le_or_gt A 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans hb
  have he : diam K.pts ≤ √(B/A) := by
    refine diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
    intro x hx y hy
    rcases (show 0 ≤ dist x y from dist_nonneg).eq_or_lt with hd|hd
    · rw [←hd]
      exact Real.sqrt_nonneg _
    have hi := Trials.chord_trial K hx hy hd hs hs'
    have ht : A ≤ B / dist x y ^ 2 := by
      unfold A B
      rw [div_div,sub_le_iff_le_add']
      exact hi
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ h,mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hd)).mp ht
  have hd := pow_le_pow_left₀ (diam_nonneg : 0 ≤ diam K.pts) he 2
  rw [Real.sq_sqrt (div_nonneg hb h.le)] at hd
  exact (le_div_iff₀' h).mp hd

end Polygon
