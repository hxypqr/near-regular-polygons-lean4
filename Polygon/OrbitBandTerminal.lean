import Polygon.OrbitBandThree
import Polygon.OrbitBandChord

/-! # The three surviving weights in the original angles -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset Wave OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d f : ℕ} [NeZero r] {O : Order n r (Fin m)}
    {U T : Finset (Fin m)} {a b c e z : Fin m} {p : Fin m → ℝ}
    {q : Fin m → Bool} {u v w : ℝ}

def triple (n : ℕ) (u v w δ : ℝ) :=
  Pole.link (beta n) (Closing.amplitude n) u v *
    (Pole.weight (beta n) (Closing.amplitude n) (v+M n) (w+M n+δ) *
     Pole.weight (beta n) (Closing.amplitude n) (w-δ) u)

omit [NeZero r] in
lemma Lift.xArg (h : Lift n w v) (q f r : Bool) :
    Lift n (Shear.xArg n q f r w) (Shear.xArg n q f r v) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_⟩
  rw [hj]
  simp only [Shear.xArg,depart]
  split_ifs <;> ring

omit [NeZero r] in
lemma Lift.yArg (h : Lift n w v) (q f r : Bool) :
    Lift n (Shear.yArg n q f r w) (Shear.yArg n q f r v) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_⟩
  rw [hj]
  simp only [Shear.yArg,arrive]
  split_ifs <;> ring

lemma edge_weight (h₅ : 5 ≤ n) (h : O.cyclic.pos a + 1 = O.cyclic.pos b)
    (ha : Lift n (units n (p a)) u) (hb : Lift n (units n (p b)) v) (q : Fin m → Bool) :
    O.factor q p (a,b) = Pole.weight (beta n) (Closing.amplitude n)
      (yArg n (q a) (mirrorFlag (O.symm a)) (O.rev a) u)
      (xArg n (q b) (mirrorFlag (O.symm b)) (O.rev b) v) := by
  simp only [factor,if_pos h,diffraction_pole h₅,neg_neg]
  exact (ha.yArg _ _ _).weight h₅ (hb.xArg _ _ _) _

theorem Segment.final_product (H : O.Segment U d a b) (K : O.Segment T f c e)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) (hd : Disjoint U T) (hz : z ∉ U ∪ T)
    (hall : insert z (U ∪ T) = Finset.univ)
    (ha : O.cyclic.pos z + 1 = O.cyclic.pos a) (hb : O.cyclic.pos b + 1 = O.cyclic.pos c)
    (he : O.cyclic.pos e + 1 = O.cyclic.pos z)
    (h₁ : Lift n (units n (p a)) u) (h₂ : Lift n (units n (p b)) u)
    (h₃ : Lift n (units n (p c)) v) (h₄ : Lift n (units n (p e)) v)
    (h₅' : Lift n (units n (p z)) w)
    (qa : q a = false) (qb : q b = false) (qc : q c = false)
    (qe : q e = false) (qz : q z = true)
    (s : Bool) (sa : O.cyclic.sign a = s) (sb : O.cyclic.sign b = s)
    (sc : O.cyclic.sign c = s) (se : O.cyclic.sign e = s) (sz : O.cyclic.sign z = !s) :
    ∏ i ∈ Finset.univ \ (Internal U ∪ Internal T), O.factor q p i =
      triple n u v w (offset (O.rev z)) := by
  rw [H.product K hr hd hz hall ha hb he,edge_weight h₅ hb h₂ h₃,
    edge_weight h₅ he h₄ h₅',edge_weight h₅ ha h₅' h₁]
  simp only [cyclic] at sa sb sc se sz
  rw [qa,qb,qc,qe,qz]
  simp only [xArg,yArg,Bool.false_eq_true,↓reduceIte,sa,sb,sc,se]
  have heq : Pole.weight (beta n) (Closing.amplitude n) (arrive n s u) (depart n s v) =
      Pole.link (beta n) (Closing.amplitude n) u v := by
    cases s
    · exact Pole.translated (beta_spec h₅).1 _ _ _
    · exact Pole.translated_right (beta_spec h₅).1 _ _ _
  rw [heq]
  exact congrArg (_ * ·) (forward_chord h₅ _ _ _ sz u v w)

end Polygon.Transfer.Shear.Order

