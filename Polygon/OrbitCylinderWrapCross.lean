import Polygon.OrbitCylinderWrapClear

/-! # A crossing before the right port, regardless of the number of turns -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real
variable {n j m : ℕ} {a b : Bool} {r s t u v z : ℝ}

def halfWay (n j : ℕ) (a : Bool) (r : ℝ) :=
  (1-r)*half n j a + r*half n j (!a)

def pitch (n j : ℕ) := circumference n j / 2

def turns : Bool → ℕ → Bool
  | a, 0 => a
  | a, k+1 => turns (!a) k

lemma half_pitch (n j : ℕ) (a : Bool) (r : ℝ) :
    halfWay n j a r + halfWay n j (!a) r = pitch n j := by
  rw [halfWay,halfWay,pitch,← half_sum n j a,Bool.not_not]
  ring

lemma pitch_pos (hn : 5 ≤ n) (hw : 0 < width n j) : 0 < pitch n j := by
  rw [pitch,cylinder]
  exact half_pos (mul_pos (Twist.trig_pos hn).2.2.2 hw)

lemma inside (hn : 5 ≤ n) (hj : j+2 ≤ n) (hw : 0 < width n j) (a : Bool)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < halfWay n j a t := by
  have h₁ := half_ge_zero hn hj a
  have h₂ := half_ge_zero hn hj (!a)
  have h₃ := half_sum n j a
  have h₄ : 0 < circumference n j/2 := pitch_pos hn hw
  unfold halfWay
  have h₅ := sub_pos.mpr ht.2
  have h₆ := ht.1
  rcases h₁.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_add]
    exact mul_pos h₆ (by linarith)
  · positivity

lemma beyond (hn : 5 ≤ n) (hj : j+2 ≤ n) (hw : 0 < width n j) (hs : switch s)
    (hb : turns (!a) m = b) (hv : -s*v < half n j (!b)) :
    half n j (!a) < s*(v+s*(m+1:ℝ)*pitch n j) := by
  have h : s*(v+s*(m+1:ℝ)*pitch n j) = s*v + (m+1:ℝ)*pitch n j := by
    rcases hs with rfl|rfl <;> ring
  rw [h]
  have h₁ : half n j a + half n j (!a) = pitch n j := half_sum n j a
  by_cases h₀ : m = 0
  · subst m
    rw [turns] at hb
    subst b
    rw [Bool.not_not] at hv
    push_cast
    linarith
  · have h₂ : half n j b + half n j (!b) = pitch n j := half_sum n j b
    have hh := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)) (pitch_pos hn hw).le
    linarith [half_ge_zero hn hj a,half_ge_zero hn hj b]

theorem cross (hn : 5 ≤ n) (hj : j+2 ≤ n) (hw : 0 < width n j)
    (hr : r < 1) (hs : switch s) (hb : turns (!a) m = b)
    (hu : s*u < halfWay n j a r) (hv : -s*v < half n j (!b))
    (hz : (1-r)*z = v-u+s*((m:ℝ)+1)*pitch n j) :
    ∃ t ∈ Set.Ioo r 1,
      u+(t-r)*z = s*halfWay n j a t ∧
      (1-t)*z = v-(-s*halfWay n j (!a) t)+s*m*pitch n j := by
  let f (d : ℝ) := s*(u+(d-r)*z)-halfWay n j a d
  have hf : Continuous f := by unfold f halfWay;fun_prop
  have h₁ : f r < 0 := by simpa [f] using sub_neg.mpr hu
  have h₂ : 0 < f 1 := by
    unfold f
    rw [hz,show u+(v-u+s*((m:ℝ)+1)*pitch n j) = v+s*(m+1:ℝ)*pitch n j by ring]
    have hh := beyond hn hj hw hs hb hv
    simpa [halfWay] using sub_pos.mpr hh
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hr.le hf.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f r) (f 1) from ⟨h₁,h₂⟩)
  have ha : u+(t-r)*z = s*halfWay n j a t := by
    have hh : s*(u+(t-r)*z) = halfWay n j a t := sub_eq_zero.mp he
    rw [← hh]
    rcases hs with rfl|rfl <;> ring
  refine ⟨t,ht,ha,?_⟩
  linear_combination hz - ha - s * half_pitch n j a t

end Polygon.Transfer.Shear.Axis.Strips.Wrap

