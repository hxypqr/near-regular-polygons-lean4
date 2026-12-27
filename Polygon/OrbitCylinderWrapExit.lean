import Polygon.OrbitCylinderWrapCount

/-! # Choosing the final room without counting a hit at the terminal vertex -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real
open scoped Classical
variable {n m : ℕ} {C : Cell n} {b : Bool} {s v z : ℝ}

def Arrives (C : Cell n) (b : Bool) (v : ℝ) :=
  if C.ends then |v| = half n C.j (!b) else b = C.right ∧ v = C.v

lemma Arrives.bound (h : Arrives C b v) : |v| ≤ half n C.j (!b) := by
  unfold Arrives at h
  split at h
  · exact h.le
  · obtain ⟨rfl,rfl⟩ := h
    rw [C.out_right];exact C.upper

lemma Arrives.strict (h : Arrives C b v) (he : ¬ C.ends) : |v| < half n C.j (!b) := by
  rw [Arrives,if_neg he] at h
  obtain ⟨rfl,rfl⟩ := h
  rw [C.out_right]
  exact C.upper.lt_of_ne he

lemma switch_eq (hs : switch s) {v a : ℝ} (hv : |v| ≤ a) (h : ¬ s*v < a) :
    v = s*a ∧ |v| = a := by
  have he : s*v = a := le_antisymm (by
    calc
      _ ≤ |s*v| := le_abs_self _
      _ = |v| := by rw [abs_mul,hs.abs,one_mul]
      _ ≤ a := hv) (le_of_not_gt h)
  have hh : 0 ≤ a := (abs_nonneg _).trans hv
  have hv' : v = s*a := by rw [← he];rcases hs with rfl|rfl <;> ring
  exact ⟨hv',by rw [hv',abs_mul,hs.abs,one_mul,abs_of_nonneg hh]⟩

theorem choose_exit (hn : 5 ≤ n) (hs : switch s) (hb : turns C.left m = b)
    (hv : Arrives C b v) (hz : z = v-C.u+s*m*pitch n C.j) :
    ∃ (d : Bool) (w : ℝ) (k : ℕ), Arrives C d w ∧ turns C.left k = d ∧
      z = w-C.u+s*k*pitch n C.j ∧ (k = 0 ∨ -s*w < half n C.j (!d)) := by
  induction m generalizing b v with
  | zero => exact ⟨b,v,0,hv,hb,hz,.inl rfl⟩
  | succ m ih =>
    by_cases hr : -s*v < half n C.j (!b)
    · exact ⟨b,v,m+1,hv,hb,hz,.inr hr⟩
    obtain ⟨he,hh⟩ := switch_eq hs.opposite hv.bound hr
    have hE : C.ends := by
      by_contra h
      exact (hv.strict h).ne hh
    have ha : turns C.left m = !b := by
      rw [turns_tail] at hb
      rw [← hb,Bool.not_not]
    refine ih ha (v:=s*half n C.j b) ?_ ?_
    · rw [Arrives,if_pos hE,Bool.not_not,abs_mul,hs.abs,one_mul,
        abs_of_nonneg (half_ge_zero hn C.valid _)]
    · rw [hz,he,Nat.cast_succ,pitch,← half_sum n C.j b]
      ring

end Polygon.Transfer.Shear.Axis.Strips.Wrap
