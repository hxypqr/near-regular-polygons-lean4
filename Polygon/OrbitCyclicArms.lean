import Polygon.OrbitEdgeWrap

/-! # Mirror compression in an actual cyclic ordering of labelled arms -/
noncomputable section
namespace Polygon.OrbitMark.Closing
open scoped Classical

structure CyclicArms (ι : Type) (l : ℕ) where
  pos : ι ≃ ZMod l
  sign : ι → Bool

namespace CyclicArms
variable {ι Γ : Type} {l : ℕ} (P : CyclicArms ι l) {a b c : ι}

def Near (a b : ι) : Prop := P.pos a + 1 = P.pos b ∨ P.pos b + 1 = P.pos a

def contact (a b : ι) : Contact :=
  if P.Near a b then (if P.sign a = P.sign b then .same else .opposite) else .absent

def Triple (a b c : ι) : Prop :=
  (P.pos a + 1 = P.pos b ∧ P.pos b + 1 = P.pos c) ∨
  (P.pos c + 1 = P.pos b ∧ P.pos b + 1 = P.pos a)

lemma same : P.contact a b = .same ↔ P.Near a b ∧ P.sign a = P.sign b := by
  unfold contact
  split_ifs <;> simp_all

lemma triple_of_near (hac : a ≠ c) (h₁ : P.Near a b) (h₂ : P.Near b c) :
    P.Triple a b c := by
  rcases h₁ with h|h <;> rcases h₂ with k|k
  · exact .inl ⟨h,k⟩
  · exact (hac (P.pos.injective (add_right_cancel (h.trans k.symm)))).elim
  · exact (hac (P.pos.injective (h.symm.trans k))).elim
  · exact .inr ⟨k,h⟩

private lemma separated (hl : 4 ≤ l) {x y z : ZMod l} (h : x + 1 = y) (k : y + 1 = z) :
    ¬(x + 1 = z ∨ z + 1 = x) := by
  subst y z
  have hi (i : ℕ) (hp : 0 < i) (hb : i < l) : (i : ZMod l) ≠ 0 := by
    intro he
    exact hb.not_ge (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff i l).mp he))
  rintro (ha|ha)
  · apply hi 1 (by decide) (by omega)
    simpa using (add_left_cancel (show x + 1 + 1 = x + 1 + 0 by rw [add_zero]; exact ha.symm))
  · apply hi 3 (by decide) (by omega)
    apply add_left_cancel (a := x)
    push_cast
    linear_combination ha

lemma no_third (hl : 4 ≤ l) (hac : a ≠ c) (h₁ : P.contact a b = .same)
    (h₂ : P.contact b c = .same) : P.contact a c = .absent := by
  have h : ¬ P.Near a c := by
    rcases P.triple_of_near hac (P.same.mp h₁).1 (P.same.mp h₂).1 with ⟨h,k⟩|⟨h,k⟩
    · exact separated hl h k
    · exact fun e => separated hl h k (Or.symm e)
  rw [contact,if_neg h]

def junction (hl : 4 ≤ l) (D : Γ → CyclicArms ι l) (a b c : ι) (hac : a ≠ c) :
    Junction Γ where
  uv i := (D i).contact a b
  vw i := (D i).contact b c
  uw i := (D i).contact a c
  outside i := (D i).no_third hl hac

def survives (a b c : ι) : Prop :=
  P.Triple a b c ∧ P.sign a = P.sign b ∧ P.sign b = P.sign c

lemma retained_iff (hac : a ≠ c) :
    P.contact a b = .same ∧ P.contact b c = .same ↔ P.survives a b c := by
  rw [same,same]
  constructor
  · rintro ⟨⟨h,k⟩,⟨t,u⟩⟩
    exact ⟨P.triple_of_near hac h t,k,u⟩
  · rintro ⟨(⟨h,k⟩|⟨h,k⟩),t,u⟩
    · exact ⟨⟨.inl h,t⟩,⟨.inl k,u⟩⟩
    · exact ⟨⟨.inr k,t⟩,⟨.inr h,u⟩⟩

theorem retained (hl : 4 ≤ l) (D : Γ → CyclicArms ι l) (hac : a ≠ c)
    (g : Γ → ℝ) (i : Γ) :
    (junction hl D a b c hac).retained g i = if (D i).survives a b c then g i else 0 := by
  simp only [Junction.retained,junction,retained_iff _ hac]

end CyclicArms
end Polygon.OrbitMark.Closing
