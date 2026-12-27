import Polygon.OrbitShearCoreLetters

/-! # Reversing the direction of every crossing in a moving outer word -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark.Closing
variable {n : ℕ} {e : Plane} {r : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Word V}

def Crossing.rev (c : Crossing n) : Crossing n where
  j := c.j
  valid := c.valid
  degree := c.degree
  divides := c.divides
  right := !c.right
  number := -c.number
  winds := by rw [neg_mul,c.winds];cases c.right <;> simp

lemma Crossing.rev_shift (c : Crossing n) : c.rev.shift = -c.shift := by
  change (if !c.right then (1:ℝ) else -1) * width n c.j = -c.shift
  rw [Crossing.shift]
  cases c.right <;> simp

theorem Outer.reverse (H : Outer n e W r) :
    ∃ U : Word V, Outer n e U (-r) ∧ ∀ z, U.wind z = (W.wind z)⁻¹ := by
  induction H with
  | fixed A =>
    rw [neg_zero]
    exact ⟨.fixed A⁻¹,.fixed _,fun _ => rfl⟩
  | pass c A hv =>
    rw [← c.rev_shift]
    refine ⟨_,Outer.pass c.rev A hv,fun z => ?_⟩
    simp [Word.wind,Crossing.rev,neg_mul,zpow_neg]
  | join ha hb iha ihb =>
    obtain ⟨U,hu,he⟩ := iha
    obtain ⟨P,hp,hf⟩ := ihb
    rw [neg_add_rev]
    refine ⟨_,Outer.join hp hu,fun z => ?_⟩
    rw [Word.wind,Word.wind,he,hf,mul_inv_rev]

end Polygon.Transfer.Shear
