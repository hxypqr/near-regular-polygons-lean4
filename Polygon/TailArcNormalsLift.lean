import Polygon.TailArcPerimeterHull
import Polygon.CornerRateClassical

/-! A local real lift for the outward normal of each marked edge. The
tangent direction is chosen by the positive orientation of the edge. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Filter Topology Real CornerRate Tangential OrbitMark OrbitFactor
open scoped ContDiff
variable {n : ℕ} [NeZero n] {R : Body}

def chord (p : space n) (i : Fin n) := displaced p (i+1) - displaced p i

def tilt (p : space n) (i : Fin n) :=
  arctan (-face (normal i) (chord p i) / tangent (normal i) (chord p i))

def theta (p : space n) (i : Fin n) := normal i + tilt p i

def delta (p : space n) (i : Fin n) := turn n + tilt p (i+1) - tilt p i

lemma chord_zero (i : Fin n) :
    chord (0 : space n) i = vertex n (i+1) - vertex n i := by
  simp [chord, displaced]

lemma reference_chord (hn : 3 ≤ n) (i : Fin n) :
    face (normal i) (chord (0 : space n) i) = 0 ∧
    tangent (normal i) (chord (0 : space n) i) = 1 := by
  let d := π / n
  let r := (2 * sin d)⁻¹
  have h₀ (j : Fin n) : vertex n j = Tangential.ray r (normal j - d) := by
    rw [vertex_expr, normal, show π / (n:ℝ) = d by rfl, add_sub_cancel_right]
    rfl
  have h₁ : vertex n (i+1) = Tangential.ray r (normal i + d) := by
    rw [h₀]
    have ht : turn n = 2*d := by unfold turn d; ring
    rcases next_normal hn i with h | h
    · rw [show normal (i+1) - d = normal i + d by linarith]
    rw [show normal (i+1) - d = normal i + d - 2*π by linarith]
    simp [Tangential.ray, cos_sub_two_pi, sin_sub_two_pi]
  have hsin : sin d ≠ 0 := by
    have h : 0 < r := radius_pos hn
    intro hh
    simp [r, hh] at h
  rw [chord_zero, h₁, h₀, map_sub, map_sub, tangent]
  simp only [Tangential.eval]
  rw [show normal i - (normal i + d) = -d by ring,
    show normal i - (normal i - d) = d by ring,
    show normal i + π / 2 - (normal i + d) = π / 2 - d by ring,
    show normal i + π / 2 - (normal i - d) = π / 2 + d by ring,
    cos_neg, sub_self, cos_pi_div_two_sub, add_comm (π/2) d, cos_add_pi_div_two]
  refine ⟨rfl, ?_⟩
  unfold r
  field_simp
  ring

lemma tilt_zero (hn : 3 ≤ n) (i : Fin n) : tilt (0 : space n) i = 0 := by
  simp [tilt, (reference_chord hn i).1]

lemma theta_zero (hn : 3 ≤ n) (i : Fin n) : theta (0 : space n) i = normal i := by
  simp [theta, tilt_zero hn]

lemma delta_zero (hn : 3 ≤ n) (i : Fin n) : delta (0 : space n) i = turn n := by
  simp [delta, tilt_zero hn]

lemma tilt_analytic (hn : 3 ≤ n) (i : Fin n) :
    AnalyticAt ℝ (fun p : space n => tilt p i) 0 := by
  have hc : ContDiff ℝ ω (fun p : space n => chord p i) := by
    unfold chord displaced
    fun_prop
  have h₁ := ((face (normal i)).toContinuousLinearMap.contDiff.comp hc).contDiffAt
    (x := (0 : space n))
  have h₂ := ((tangent (normal i)).toContinuousLinearMap.contDiff.comp hc).contDiffAt
    (x := (0 : space n))
  have hnz : tangent (normal i) (chord (0 : space n) i) ≠ 0 :=
    (reference_chord hn i).2.trans_ne one_ne_zero
  exact ((Real.contDiff_arctan (n := ω)).contDiffAt.comp _ (h₁.neg.div h₂ hnz)).analyticAt

lemma theta_analytic (hn : 3 ≤ n) (i : Fin n) :
    AnalyticAt ℝ (fun p : space n => theta p i) 0 :=
  analyticAt_const.add (tilt_analytic hn i)

lemma delta_analytic (hn : 3 ≤ n) (i : Fin n) :
    AnalyticAt ℝ (fun p : space n => delta p i) 0 :=
  (analyticAt_const.add (tilt_analytic hn (i+1))).sub (tilt_analytic hn i)

lemma theta_continuous (hn : 3 ≤ n) (i : Fin n) :
    ContinuousAt (fun p : space n => theta p i) 0 :=
  (theta_analytic hn i).continuousAt

lemma delta_continuous (hn : 3 ≤ n) (i : Fin n) :
    ContinuousAt (fun p : space n => delta p i) 0 :=
  (delta_analytic hn i).continuousAt

lemma chord_coordinates (hn : 3 ≤ n) :
    ∀ᶠ p in 𝓝 (0 : space n), ∀ i, face (theta p i) (chord p i) = 0 ∧
      0 < tangent (theta p i) (chord p i) := by
  refine eventually_all.mpr fun i => ?_
  have h₀ : Continuous (fun p : space n => tangent (normal i) (chord p i)) := by
    unfold chord displaced
    exact (tangent (normal i)).continuous_of_finiteDimensional.comp (by fun_prop)
  have h₁ : ContinuousAt (fun p : space n => tangent (theta p i) (chord p i)) 0 := by
    have hh := theta_continuous hn i
    simp only [tangent, face, LinearMap.coe_mk, AddHom.coe_mk, chord, displaced]
    fun_prop
  have h₂ : 0 < tangent (normal i) (chord (0 : space n) i) :=
    zero_lt_one.trans_eq (reference_chord hn i).2.symm
  have h₃ : 0 < tangent (theta 0 i) (chord (0 : space n) i) := by
    rw [theta_zero hn]
    exact h₂
  filter_upwards [h₀.continuousAt.eventually (lt_mem_nhds h₂),
    h₁.eventually (lt_mem_nhds h₃)] with p hp hq
  refine ⟨?_, hq⟩
  have hne : tangent (normal i) (chord p i) ≠ 0 := (show 0 < tangent (normal i) (chord p i) from hp).ne'
  rw [theta, turn_right, tilt, Real.sin_arctan, Real.cos_arctan]
  field_simp
  ring

end Polygon.Tail.Fan

