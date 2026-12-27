import Polygon.CornerRateOuter

/-! The side lengths in a regular normal fan form a cyclic difference
operator on support numbers. Its pairing with the constant support
vector gives the mixed coefficient of the area polynomial. -/

noncomputable section
namespace Polygon.CornerRate
open Real Set Tangential MeasureTheory

variable {n : ℕ} {H : Set Plane} {h : ℝ → ℝ}

def width (h : ℝ → ℝ) (i : Fin n) := edgeWidth h (normal i) (turn n) (turn n)
def base (n : ℕ) := fun _ : ℝ => apothem n

def areaForm (n : ℕ) (h : ℝ → ℝ) :=
  (∑ i : Fin n, h (normal i)*width h i)/2

lemma support_periodic (H : Set Plane) : Function.Periodic (support H) (2*π) := by
  intro x
  have h : face (x+2*π) = face x := by
    ext v
    simp [face,cos_add_two_pi,sin_add_two_pi]
  rw [support,support,h]

lemma turn_mul (hn : 3 ≤ n) : (n:ℝ)*turn n = 2*π := by
  unfold turn
  rw [mul_div_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega))]

lemma turn_sin (hn : 3 ≤ n) : 0 < sin (turn n) :=
  sin_pos_of_pos_of_lt_pi (turn_mem hn).1 (turn_mem hn).2

lemma next_normal [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    normal i + turn n = normal (i+1) ∨ normal i + turn n = normal (i+1) + 2*π := by
  have hv : (1:Fin n).val = 1 := by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  by_cases hi : i.val+1 < n
  · left
    rw [normal,normal,Fin.val_add,hv,Nat.mod_eq_of_lt hi,Nat.cast_add,Nat.cast_one]
    ring
  · right
    have he : i.val+1 = n := by omega
    have h' : (i.val:ℝ)+1 = n := by exact_mod_cast he
    rw [normal,normal,Fin.val_add,hv,he,Nat.mod_self,Nat.cast_zero]
    linear_combination turn n * h' + turn_mul hn

lemma prev_normal [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    normal i - turn n = normal (i-1) ∨ normal i - turn n = normal (i-1) - 2*π := by
  have h := next_normal hn (i-1)
  rw [sub_add_cancel] at h
  rcases h with h|h
  · left; linarith
  · right; linarith

lemma width_relation [NeZero n] (hn : 3 ≤ n) (hh : Function.Periodic h (2*π)) (i : Fin n) :
    width h i * sin (turn n) =
      h (normal (i+1)) + h (normal (i-1)) - 2*h (normal i)*cos (turn n) := by
  have hp : h (normal i + turn n) = h (normal (i+1)) := by
    rcases next_normal hn i with he|he
    · rw [he]
    rw [he,hh]
  have hm : h (normal i - turn n) = h (normal (i-1)) := by
    rcases prev_normal hn i with he|he
    · rw [he]
    rw [he,hh.sub_eq]
  unfold width edgeWidth edgeOffset
  rw [add_mul,div_mul_cancel₀ _ (turn_sin hn).ne',div_mul_cancel₀ _ (turn_sin hn).ne',hp,hm]
  ring

lemma apothem_turn (hn : 3 ≤ n) :
    2*apothem n*(1-cos (turn n)) = sin (turn n) := by
  have hd := (geom hn).1
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl : π/n < π := (div_lt_iff₀ hp).mpr (by nlinarith [pi_pos])
  have hs := sin_pos_of_pos_of_lt_pi hd hl
  unfold apothem
  rw [show turn n = 2*(π/n) by unfold turn; ring,cos_two_mul,sin_two_mul]
  field_simp
  linear_combination (-2*cos (π/n)) * sin_sq_add_cos_sq (π/n)

lemma width_base (hn : 3 ≤ n) (i : Fin n) : width (base n) i = 1 := by
  apply mul_right_cancel₀ (turn_sin hn).ne'
  unfold width edgeWidth edgeOffset base
  rw [add_mul,div_mul_cancel₀ _ (turn_sin hn).ne',one_mul]
  linarith only [apothem_turn hn]

lemma width_shrink (hn : 3 ≤ n) (s : ℝ) (H : Set Plane) (i : Fin n) :
    width (shrink n s H) i = 1 - s * width (support H) i := by
  rw [← width_base hn i]
  unfold width shrink edgeWidth edgeOffset base
  ring

lemma width_sum (hn : 3 ≤ n) (hh : Function.Periodic h (2*π)) :
    apothem n * (∑ i : Fin n, width h i) = ∑ i : Fin n, h (normal i) := by
  haveI : NeZero n := ⟨by omega⟩
  have hp : (∑ i : Fin n, h (normal (i+1))) = ∑ i : Fin n, h (normal i) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin n)) (fun i => h (normal i))
  have hm : (∑ i : Fin n, h (normal (i-1))) = ∑ i : Fin n, h (normal i) :=
    Equiv.sum_comp (Equiv.subRight (1:Fin n)) (fun i => h (normal i))
  apply mul_right_cancel₀ (turn_sin hn).ne'
  rw [mul_assoc,Finset.sum_mul]
  simp_rw [width_relation hn hh]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hp,hm,
    ← Finset.sum_mul,← Finset.mul_sum]
  linear_combination (∑ i : Fin n, h (normal i)) * apothem_turn hn

theorem mixed_form (hn : 3 ≤ n) (s : ℝ) (H : Set Plane) :
    areaForm n (shrink n s H) = areaForm n (base n) -
      s*(∑ i : Fin n, support H (normal i)) + s^2 * areaForm n (support H) := by
  have he (i : Fin n) :
      shrink n s H (normal i)*width (shrink n s H) i =
      base n (normal i)*width (base n) i -
      s * (support H (normal i) + apothem n * width (support H) i) +
      s^2 * (support H (normal i) * width (support H) i) := by
    rw [width_shrink hn,width_base hn]
    unfold shrink base
    ring
  unfold areaForm
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,← Finset.mul_sum,width_sum hn (support_periodic H)]
  ring

end Polygon.CornerRate
