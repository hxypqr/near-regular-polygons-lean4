import Polygon.CornerRateWidths

/-! In a regular normal fan, the two adjacent inequalities cut out the
entire side if all cyclic widths are nonnegative. The proof propagates
the support deficit to both sides of the starting normal. -/

noncomputable section
namespace Polygon.CornerRate
open Real Set Tangential

variable {n : ℕ} {h : ℝ → ℝ}

private lemma sin_rec (d : ℝ) (k : ℕ) :
    sin (↑(k+2)*d) + sin (↑k*d) = 2*cos d*sin (↑(k+1)*d) := by
  have h₁ : (↑(k+2):ℝ)*d = ↑(k+1)*d+d := by push_cast; ring
  have h₂ : (↑k:ℝ)*d = ↑(k+1)*d-d := by push_cast; ring
  rw [h₁,h₂,sin_add,sin_sub]
  ring

private lemma sin_step (hn : 3 ≤ n) {k : ℕ} (hk : 2*k ≤ n) :
    0 ≤ sin (↑k*turn n) := by
  have hp := (turn_mem hn).1
  have h : (2:ℝ)*k ≤ n := by exact_mod_cast hk
  apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
  linarith only [turn_mul hn,mul_le_mul_of_nonneg_right h hp.le]

private lemma sin_step_pos (hn : 3 ≤ n) {k : ℕ} (hk : 2*k < n) (hk' : 0 < k) :
    0 < sin (↑k*turn n) := by
  have hp := (turn_mem hn).1
  have h : (2:ℝ)*k < n := by exact_mod_cast hk
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  linarith only [turn_mul hn,mul_lt_mul_of_pos_right h hp]

lemma deficit_half (hn : 3 ≤ n) (g : ℕ → ℝ) (h₀ : g 0 = 0) (h₁ : 0 ≤ g 1)
    (hrec : ∀ k, 2*g (k+1)*cos (turn n) ≤ g (k+2) + g k) :
    ∀ k, 2*k ≤ n → 0 ≤ g k := by
  have aux (k : ℕ) (hk : 2*(k+1) ≤ n) :
      0 ≤ g (k+1) ∧ g k * sin (↑(k+1)*turn n) ≤ g (k+1) * sin (↑k*turn n) := by
    induction k with
    | zero => exact ⟨h₁,by simp [h₀]⟩
    | succ k ih =>
      obtain ⟨hg,hw⟩ := ih (by omega)
      have hs := sin_step_pos hn (k:=k+1) (by omega) (by omega)
      have hh : g (k+1) * sin (↑(k+2)*turn n) ≤ g (k+2) * sin (↑(k+1)*turn n) := by
        have h := congrArg (fun z : ℝ => z * g (k+1)) (sin_rec (turn n) k)
        linarith only [hw,h,mul_le_mul_of_nonneg_right (hrec k) hs.le]
      refine ⟨?_,hh⟩
      exact nonneg_of_mul_nonneg_left ((mul_nonneg hg (sin_step hn hk)).trans hh) hs
  rintro (_|k) hk
  · exact h₀.ge
  exact (aux k hk).1

open scoped Fin.CommRing in
lemma deficit_cycle [NeZero n] (hn : 3 ≤ n) (g : Fin n → ℝ) (i : Fin n)
    (h₀ : g i = 0) (hp : 0 ≤ g (i+1)) (hm : 0 ≤ g (i-1))
    (hrec : ∀ j, 2*g j*cos (turn n) ≤ g (j+1) + g (j-1)) (j : Fin n) :
    0 ≤ g j := by
  have h₁ : ∀ k : ℕ, 2*k ≤ n → 0 ≤ g (i+(Nat.cast k:Fin n)) := by
    apply deficit_half hn (fun k => g (i+(Nat.cast k:Fin n))) (by simpa using h₀) (by simpa using hp)
    intro k
    rw [Nat.cast_succ,Nat.cast_succ,Nat.cast_succ,← add_assoc,← add_assoc,← add_assoc]
    simpa using hrec (i+(Nat.cast k:Fin n)+1)
  have h₂ : ∀ k : ℕ, 2*k ≤ n → 0 ≤ g (i-(Nat.cast k:Fin n)) := by
    apply deficit_half hn (fun k => g (i-(Nat.cast k:Fin n))) (by simpa using h₀) (by simpa using hm)
    intro k
    rw [Nat.cast_succ,Nat.cast_succ,Nat.cast_succ,← sub_sub,← sub_sub,← sub_sub,add_comm]
    simpa using hrec (i-(Nat.cast k:Fin n)-1)
  let k := j-i
  by_cases hk : 2*k.val ≤ n
  · have he := h₁ k.val hk
    rw [Fin.cast_val_eq_self,show i+k = j by unfold k; abel] at he
    exact he
  have he := h₂ (n-k.val) (by omega)
  rw [Nat.cast_sub (Nat.le_of_lt k.isLt),Fin.natCast_self,Fin.cast_val_eq_self,
    show i-(0-k) = j by unfold k; abel] at he
  exact he

def shifted (h : ℝ → ℝ) (x : Plane) := fun θ => h θ - face θ x

lemma shifted_periodic (hh : Function.Periodic h (2*π)) (x : Plane) :
    Function.Periodic (shifted h x) (2*π) := by
  intro θ
  have h' : face (θ+2*π) = face θ := by
    ext v
    simp [face,cos_add_two_pi,sin_add_two_pi]
  rw [shifted,shifted,hh,h']

lemma shifted_width (_hn : 3 ≤ n) (h : ℝ → ℝ) (x : Plane) (i : Fin n) :
    width (shifted h x) i = width h i := by
  unfold width edgeWidth edgeOffset shifted
  rw [turn_right,turn_left]
  field_simp
  ring

lemma adjacent_suffice [NeZero n] (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 ≤ width h i) (i : Fin n) (x : Plane)
    (h₀ : face (normal i) x = h (normal i))
    (hp : face (normal (i+1)) x ≤ h (normal (i+1)))
    (hm : face (normal (i-1)) x ≤ h (normal (i-1))) :
    x ∈ shape n h := by
  have hg (j : Fin n) : 2*shifted h x (normal j)*cos (turn n) ≤
      shifted h x (normal (j+1)) + shifted h x (normal (j-1)) := by
    have h₁ := width_relation hn (shifted_periodic hh x) j
    rw [shifted_width hn] at h₁
    exact sub_nonneg.mp (h₁ ▸ mul_nonneg (hw j) (turn_sin hn).le)
  intro j
  exact sub_nonneg.mp (deficit_cycle hn (fun k => shifted h x (normal k)) i
    (sub_eq_zero.mpr h₀.symm) (sub_nonneg.mpr hp) (sub_nonneg.mpr hm) hg j)

end Polygon.CornerRate
