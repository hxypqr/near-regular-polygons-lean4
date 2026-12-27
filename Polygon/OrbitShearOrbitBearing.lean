import Polygon.OrbitCylinderBearing

/-! # Directions modulo the polygon's angular lattice -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Atlas
open OrbitMark Real
variable {n : ℕ} {D : Atlas n} {s t L : ℝ}

lemma along.neg (h : D.along t L) (hr : D.Reflects) : D.along (-t) L := by
  simpa [along,dx,dy] using hr h

lemma along.shift_nat (h : D.along t L) (k : ℕ) : D.along (t+k*(π/n)) L := by
  have he := D.rotate h k
  rwa [(rotate_components k t L).1,(rotate_components k t L).2] at he

lemma along.shift_int (h : D.along t L) (hr : D.Reflects) (k : ℤ) :
    D.along (t+k*(π/n)) L := by
  cases k with
  | ofNat k => exact_mod_cast h.shift_nat k
  | negSucc k =>
    have he := ((h.neg hr).shift_nat (k+1)).neg hr
    convert he using 1
    push_cast
    ring

lemma along.add_period (h : D.along t L) (k : ℤ) : D.along (k*(2*π)+t) L := by
  rw [add_comm]
  simpa [along,dx,dy,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi] using h

lemma along.of_cos (h : D.along t L) (hr : D.Reflects) (he : cos t = cos s) :
    D.along s L := by
  obtain ⟨k,hk|hk⟩ := Real.cos_eq_cos_iff.mp he
  · rw [hk]
    convert h.add_period k using 1
    ring
  · rw [hk,sub_eq_add_neg]
    convert (h.neg hr).add_period k using 1
    ring

lemma lattice_of_pole (hn : 5 ≤ n) (h : cos (π^2 / wedge n) = cos (π*s / wedge n)) :
    ∃ k : ℤ, s = k*(π/n) := by
  have hw := wedge_pos hn
  have he : (n:ℝ) * (π/n) = π := mul_div_cancel₀ _ (by positivity)
  have hw' : wedge n = ((n:ℝ)-2)*(π/n) := by rw [wedge,sub_mul,he,mul_div_assoc]
  obtain ⟨k,hk|hk⟩ := Real.cos_eq_cos_iff.mp h
  · have hs : s = k*(wedge n+wedge n)+π := by field_simp at hk;linarith
    refine ⟨k*((n:ℤ)-2)*2+n,?_⟩
    rw [hs,hw']
    push_cast
    linear_combination -he
  · have hs : s = k*(wedge n+wedge n)-π := by field_simp at hk;linarith
    refine ⟨k*((n:ℤ)-2)*2-n,?_⟩
    rw [hs,hw']
    push_cast
    linear_combination he

lemma along.pole (h : D.along t L) (hn : 5 ≤ n) (hr : D.Reflects)
    (hg : cos (π^2 / wedge n) = cos (π*(s-t) / wedge n) ∨
          cos (π^2 / wedge n) = cos (π*(s+t) / wedge n)) : D.along s L := by
  rcases hg with hg|hg
  · obtain ⟨k,hk⟩ := lattice_of_pole hn hg
    rw [show s = t+k*(π/n) by linarith]
    exact h.shift_int hr k
  · obtain ⟨k,hk⟩ := lattice_of_pole hn hg
    rw [show s = -t+k*(π/n) by linarith]
    exact (h.neg hr).shift_int hr k

end Polygon.Transfer.Shear.Axis.Atlas

