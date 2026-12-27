import Polygon.CapacityContactNear
import Polygon.CornerRateWidths

/-! Real lifts for the supporting normals of the actual contact
polygon in the common registration of the inner and outer domains. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Tangential CornerRate

variable {n : ℕ}

def tilt (i : Fin n) (v : Plane) : ℝ :=
  arctan (tangent (normal i) v / face (normal i) v)

def angle (w : Fin n → Plane) (i : Fin n) := normal i + tilt i (w i)

lemma lift {i : Fin n} {v : Plane} (hv : ‖v‖ = 1) (hp : 0 < face (normal i) v) :
    v = ray 1 (normal i + tilt i v) := by
  let a := normal i
  have h : (tangent a v)^2 + (face a v)^2 = 1 := by rw [frame_norm,hv,one_pow]
  have hp' : 0 < face a v := hp
  have he : √(1 + (tangent a v/face a v)^2) = 1 / face a v := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linarith
  apply pair_injective (s := a) (t := a+π/2) (by simp)
  · change face a v = face a (ray 1 (a + arctan (tangent a v / face a v)))
    rw [eval,one_mul,show ∀ x, a - (a + x) = -x from fun x => by ring,cos_neg,cos_arctan,he]
    field_simp
  · change tangent a v = face (a+π/2) (ray 1 (a + arctan (tangent a v / face a v)))
    rw [eval,one_mul,add_sub_add_left_eq_sub,cos_pi_div_two_sub,sin_arctan,he]
    field_simp

lemma base_face (i : Fin n) : face (normal i) (Contact.normal n i) = 1 := by
  change face (normal i) (ray 1 (normal i)) = 1
  simp [eval]

lemma base_tangent (i : Fin n) : tangent (normal i) (Contact.normal n i) = 0 := by
  change face (normal i+π/2) (ray 1 (normal i)) = 0
  simp [eval]

lemma tilt_limit {v : ℕ → Plane} {i : Fin n} (h : Tendsto v atTop (𝓝 (Contact.normal n i))) :
    Tendsto (fun k => tilt i (v k)) atTop (𝓝 0) := by
  have h₁ := ((face (normal i)).continuous_of_finiteDimensional.tendsto _).comp h
  have h₂ := ((tangent (normal i)).continuous_of_finiteDimensional.tendsto _).comp h
  rw [base_face] at h₁
  rw [base_tangent] at h₂
  simpa only [zero_div,arctan_zero] using! (continuous_arctan.tendsto _).comp (h₂.div h₁ one_ne_zero)

variable [NeZero n]

def gap (w : Fin n → Plane) (i : Fin n) := turn n + tilt i (w i) - tilt (i-1) (w (i-1))

def exponent (w : Fin n → Plane) (i : Fin n) := π / (π - gap w i)

lemma forward (hn : 3 ≤ n) (w : Fin n → Plane) (i : Fin n) :
    ray 1 (angle w (i-1) + gap w i) = ray 1 (angle w i) := by
  have hh := next_normal hn (i-1)
  rw [sub_add_cancel] at hh
  rcases hh with h|h
  · rw [show angle w (i-1) + gap w i = angle w i by unfold angle gap; linarith]
  rw [show angle w (i-1) + gap w i = angle w i + 2*π by unfold angle gap; linarith]
  simp [ray,cos_add_two_pi,sin_add_two_pi]

lemma gap_limit {w : ℕ → Fin n → Plane}
    (h : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (Contact.normal n i))) (i : Fin n) :
    Tendsto (fun k => gap (w k) i) atTop (𝓝 (turn n)) := by
  simpa only [add_zero,sub_zero] using!
    ((tilt_limit (h i)).const_add (turn n)).sub (tilt_limit (h (i-1)))

lemma exponent_limit (hn : 3 ≤ n) {w : ℕ → Fin n → Plane}
    (h : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (Contact.normal n i))) (i : Fin n) :
    Tendsto (fun k => exponent (w k) i) atTop (𝓝 ((n:ℝ)/(n-2:ℝ))) := by
  have hp := sub_pos.mpr (turn_mem hn).2
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n:ℝ) - 2 ≠ 0 := by linarith
  have he : π / (π - turn n) = (n:ℝ)/(n-2:ℝ) := by
    rw [div_eq_div_iff hp.ne' hne,mul_sub,mul_sub,turn_mul hn]
    ring
  rw [← he]
  exact tendsto_const_nhds.div ((gap_limit h i).const_sub π) hp.ne'

end Polygon.Capacity.Corner
