import Polygon.OrbitCylinderLength

/-! # Even and odd edge-length contributions to the unfolded displacement -/
noncomputable section
namespace Polygon.Mirror.Cylinder
open Finset Module
variable {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Edges n E) (x : E) (j : ZMod n) {l : ℕ}

theorem centered_total (hl : n ∣ l) :
    evenTotal (fun i => D.centered i x) l j = l * D.alternatingPart j x := by
  have ha := alternating_total (D.sum_centered x) hl
  have hj := total_shift ha j.val
  rw [ZMod.natCast_zmod_val] at hj
  rw [hj, Edges.alternatingPart]
  split
  next he =>
    obtain ⟨b,rfl⟩ := hl
    rw [total_even (D.sum_centered x) he]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, Nat.cast_mul]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
  next he =>
    have hz := total_shift ha n
    rw [ZMod.natCast_self, (Nat.not_even_iff_odd.mp he).neg_one_pow] at hz
    rw [show evenTotal (fun i => D.centered i x) l 0 = 0 by linarith]
    simp

lemma length_sum (l : ℕ) :
    (∑ k ∈ range l, D.length (j+2*(k:ZMod n)) x) =
      evenTotal (fun i => D.centered i x) l j + l * D.mean x := by
  simp only [evenTotal,Edges.centered,LinearMap.sub_apply,sum_sub_distrib,sum_const,
    card_range,nsmul_eq_mul,sub_add_cancel]

lemma even_lengths (hl : n ∣ l) :
    (∑ k ∈ range (l+1), D.length (j+2*(k:ZMod n)) x) =
      D.length j x + l * (D.mean x + D.alternatingPart j x) := by
  rw [sum_range_succ, length_sum, centered_total D x j hl]
  obtain ⟨b,rfl⟩ := hl
  simp
  ring

lemma odd_lengths (hl : n ∣ l) :
    (∑ k ∈ range l, D.length (j+1+2*(k:ZMod n)) x) =
      l * (D.mean x - D.alternatingPart j x) := by
  rw [length_sum, alternating_total (D.sum_centered x) hl, centered_total D x j hl]
  ring

end Polygon.Mirror.Cylinder

