import Polygon.TailFanMap

/-! # Strict supporting lines of the marked fan

The reference signed area at three vertices factors into the three
half-angle sines. A cyclic shift handles the edge crossing index zero.
There are only finitely many strict inequalities to preserve. -/
noncomputable section
namespace Polygon.Tail.Fan
open OrbitMark Selection Filter Topology Real

variable {n : ℕ} [NeZero n]

private lemma sine_gap (a b : ℝ) :
    sin a - (sin b + sin (a-b)) =
      4 * sin (a/2) * sin (b/2) * sin ((b-a)/2) := by
  have h₁ (u v : ℝ) : sin (u+v) + sin (u-v) = 2*sin u*cos v := by
    rw [sin_add,sin_sub]
    ring
  have h₂ (u v : ℝ) : cos (u-v) - cos (u+v) = 2*sin u*sin v := by
    rw [cos_sub,cos_add]
    ring
  have h₃ := h₁ (a/2) (b-a/2)
  rw [show a/2 + (b-a/2) = b by ring,show a/2 - (b-a/2) = a-b by ring] at h₃
  have h₄ := h₂ (b/2) ((b-a)/2)
  rw [show b/2-(b-a)/2 = a/2 by ring,show b/2+(b-a)/2 = b-a/2 by ring] at h₄
  have h₅ := sin_two_mul (a/2)
  rw [show 2*(a/2) = a by ring] at h₅
  rw [h₃,h₅]
  linear_combination 2 * sin (a/2) * h₄

omit [NeZero n] in
private lemma cyclic_wedge (i k l : Fin n) :
    wedge (vertex n (i+k)) (vertex n (i+l)) =
      (radius n)^2 * sin (OrbitMark.angle l - OrbitMark.angle k) := by
  have he : sin (OrbitMark.angle (i+l) - OrbitMark.angle (i+k)) =
      sin (OrbitMark.angle l - OrbitMark.angle k) := by
    rw [sin_sub,(angle_add i l).1,(angle_add i l).2,(angle_add i k).1,(angle_add i k).2,
      ← sin_sub,add_sub_add_left_eq_sub]
  rw [← he,vertex_coords,vertex_coords]
  simp [wedge,sin_sub]
  ring

private lemma ordered_angles (hn : 3 ≤ n) {k : Fin n} (h₀ : k ≠ 0) (h₁ : k ≠ 1) :
    0 < OrbitMark.angle (1:Fin n) ∧
      OrbitMark.angle (1:Fin n) < OrbitMark.angle k ∧ OrbitMark.angle k < 2*π := by
  have hu : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h0 : k.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have h1 : k.val ≠ 1 := fun h => h₁ (Fin.ext (h.trans hu.symm))
  have hl : 1 < (k.val:ℝ) := by exact_mod_cast (show 1 < k.val by omega)
  have hr : (k.val:ℝ) < n := by exact_mod_cast k.isLt
  unfold OrbitMark.angle
  rw [hu,Nat.cast_one]
  refine ⟨by positivity,div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hl (by positivity)) (by positivity),?_⟩
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr (mul_lt_mul_of_pos_left hr (by positivity))

theorem vertex_support (hn : 3 ≤ n) (i j : Fin n) (h₀ : j ≠ i) (h₁ : j ≠ i+1) :
    wedge (vertex n i) (vertex n j) + wedge (vertex n j) (vertex n (i+1)) <
      wedge (vertex n i) (vertex n (i+1)) := by
  let k := j-i
  have he : i+k = j := add_sub_cancel _ _
  have hk₀ : k ≠ 0 := fun h => h₀ (he.symm.trans (by rw [h,add_zero]))
  have hk₁ : k ≠ 1 := fun h => h₁ (he.symm.trans (by rw [h]))
  obtain ⟨ha,hb,hc⟩ := ordered_angles hn hk₀ hk₁
  have h₂ := cyclic_wedge i 0 k
  have h₃ := cyclic_wedge i k 1
  have h₄ := cyclic_wedge i 0 1
  have hz : OrbitMark.angle (0:Fin n) = 0 := by simp [OrbitMark.angle]
  rw [he,add_zero,hz,sub_zero] at h₂
  rw [he] at h₃
  rw [add_zero,hz,sub_zero] at h₄
  rw [h₂,h₃,h₄,← mul_add]
  apply mul_lt_mul_of_pos_left _ (pow_pos (radius_pos hn) 2)
  rw [← sub_pos,sine_gap]
  have hp := sin_pos_of_pos_of_lt_pi (by linarith : 0 < OrbitMark.angle (1:Fin n)/2)
    (by linarith)
  have hq := sin_pos_of_pos_of_lt_pi (by linarith : 0 < OrbitMark.angle k/2)
    (by linarith)
  have hr := sin_pos_of_pos_of_lt_pi
    (by linarith : 0 < (OrbitMark.angle k-OrbitMark.angle (1:Fin n))/2) (by linarith)
  positivity

theorem support (hn : 3 ≤ n) : ∀ᶠ p in 𝓝 (0 : space n),
    let v := fun i => vertex n i + read i p
    ∀ i j : Fin n, j ≠ i → j ≠ i+1 →
      wedge (v i) (v j) + wedge (v j) (v (i+1)) < wedge (v i) (v (i+1)) := by
  let v (p : space n) (i : Fin n) := vertex n i + read i p
  let w (i j : Fin n) (p : space n) := wedge (v p i) (v p j)
  have hc (i j : Fin n) : Continuous (w i j) := by
    unfold w v wedge
    fun_prop
  change ∀ᶠ p in 𝓝 (0:space n), ∀ i j : Fin n, j ≠ i → j ≠ i+1 →
    w i j p + w j (i+1) p < w i (i+1) p
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h₀ : j = i
  · exact Eventually.of_forall fun _ h => (h h₀).elim
  by_cases h₁ : j = i+1
  · exact Eventually.of_forall fun _ _ h => (h h₁).elim
  have he : w i j 0 + w j (i+1) 0 < w i (i+1) 0 := by
    simpa only [w,v,map_zero,add_zero] using vertex_support hn i j h₀ h₁
  have ho := ((hc i j).add (hc j (i+1))).continuousAt.eventually_lt
    (hc i (i+1)).continuousAt he
  exact ho.mono fun _ h _ _ => h

end Polygon.Tail.Fan
