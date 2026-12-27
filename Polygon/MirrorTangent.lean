import Polygon.MirrorCoordinates

/-! The regular polygon tangent slice in edge coordinates: linearized closure
and zero mean angular displacement. -/
noncomputable section
namespace Polygon.Mirror.Tangent
open ZMod AddChar Finset

abbrev Raw (n : ℕ) := (ZMod n → ℝ) × (ZMod n → ℝ)

/-- First variation of the closed-edge equation in the complex plane. -/
def closing {n : ℕ} [NeZero n] (x : Raw n) : ℂ :=
  ∑ j, ((x.1 j : ℂ) + Complex.I * x.2 j) * stdAddChar j

def slice (n : ℕ) [NeZero n] : Submodule ℝ (Raw n) where
  carrier := {x | (∑ j, x.2 j) = 0 ∧ closing x = 0}
  zero_mem' := by simp [closing]
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨by simp [sum_add_distrib,hx,hy], ?_⟩
    rw [show (0:ℂ) = closing x + closing y by rw [hx', hy', add_zero], closing, closing,
      closing, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp
    ring
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    refine ⟨by simp [← mul_sum,hx], ?_⟩
    rw [← mul_zero (r:ℂ), ← hx', closing, closing, mul_sum]
    apply sum_congr rfl
    intro j _
    simp
    ring

def data (n : ℕ) [NeZero n] : Edges n (slice n) where
  length j := { toFun x := x.val.1 j, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  direction j := { toFun x := x.val.2 j, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  rotation x := x.property.1
  separate _ hx hy := Subtype.ext (Prod.ext (funext hx) (funext hy))

variable {n : ℕ} [NeZero n]
def signs (n : ℕ) [NeZero n] (j : ZMod n) := (-1:ℝ)^j.val

lemma signs_cast (he : Even n) (j : ℕ) : signs n j = (-1)^j := by
  rw [signs, ZMod.val_natCast]
  calc
    _ = (-1:ℝ)^(j%n+n*(j/n)) := by rw [pow_add, pow_mul, he.neg_one_pow, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

lemma signs_next (he : Even n) (j : ZMod n) : signs n (j+1) = -signs n j := by
  have h := signs_cast he (j.val+1)
  rw [Nat.cast_succ, ZMod.natCast_zmod_val, pow_succ] at h
  rw [h, signs]
  ring

lemma signs_sum (he : Even n) : ∑ j, signs n j = 0 := by
  have h : ∑ j : ZMod n, signs n (j+1) = ∑ j, signs n j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (signs n)
  simp only [signs_next he, sum_neg_distrib] at h
  linarith

private lemma non_opposite (hn : 5 ≤ n) :
    stdAddChar (1 : ZMod n) + 1 ≠ 0 := by
  intro h
  have hz : ((2 : ℕ) : ZMod n) = 0 := by
    apply injective_stdAddChar
    rw [show ((2:ℕ) : ZMod n) = 1+1 by norm_num, map_add_eq_mul,
      add_eq_zero_iff_eq_neg.mp h, map_zero_eq_one]
    norm_num
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 n).mp hz)
  omega

/-- Infinitesimal closure of the alternating angular displacement. -/
lemma signs_closing (hn : 5 ≤ n) (he : Even n) : closing (0, signs n) = 0 := by
  let f (j : ZMod n) := Complex.I * signs n j * stdAddChar j
  have h : ∑ j : ZMod n, f (j+1) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f
  have hg (j : ZMod n) : f (j+1) = -stdAddChar (1 : ZMod n) * f j := by
    unfold f
    rw [signs_next he, Complex.ofReal_neg, map_add_eq_mul]
    ring
  simp only [hg, ← mul_sum] at h
  have hz : ∑ j, f j = 0 := by
    apply (mul_eq_zero.mp (show (stdAddChar (1:ZMod n) + 1) * (∑ j, f j) = 0 by
      linear_combination - h)).resolve_left (non_opposite hn)
  simpa only [closing, Pi.zero_apply, Complex.ofReal_zero, zero_add] using hz

def alternatingVector (hn : 5 ≤ n) (he : Even n) : slice n :=
  ⟨(0, signs n), signs_sum he, signs_closing hn he⟩

end Polygon.Mirror.Tangent

