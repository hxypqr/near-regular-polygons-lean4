import Polygon.OrbitBandTerminal

/-! # Canonical three-link product for every surviving placement -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset Wave OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k l l' : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {o o' : Fin m → ℕ} {z : Fin m}

omit [NeZero n] in
lemma reverse_triple (h₅ : 5 ≤ n) (u v w : ℝ) (rev : Bool) :
    triple n v u w (offset rev) = triple n u v w (offset (!rev)) := by
  have ho : offset (!rev) = -offset rev := by cases rev <;> norm_num [offset]
  rw [triple,triple,ho,Pole.link_symm _ _ v u,
    show w+M n+offset rev = w+offset rev+M n by ring,
    show w+M n+ -offset rev = w-offset rev+M n by ring,
    translate_both h₅,translate_both h₅,sub_neg_eq_add,
    Pole.weight_symm _ _ u _,Pole.weight_symm _ _ v _,mul_comm (Pole.weight _ _ _ _)]

theorem StringOf.flag (H : StringOf F D l T o E w) (i : Fin k) : w i = 0 ∨ w i = 1 := by
  induction H with
  | center => exact .inr rfl
  | pair _ _ _ _ _ _ _ _ ih =>
    unfold prune
    split
    · exact ih
    · exact .inl rfl

def sense (O : Order n r (Fin m)) (z : Fin m) (U : Finset (Fin m)) :=
  if O.cyclic.pos.symm (O.cyclic.pos z + 1) ∈ U then O.rev z else !(O.rev z)

theorem StringOf.terminal (J : StringOf F D l' U o' E' w') (H : StringOf F D l T o E w)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) (hl : l+2 < r) (hl' : l'+2 < r)
    (dl : n ∣ l) (dl' : n ∣ l') (hd : Disjoint U T)
    (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (i : Fin k) (hi : w' i * w i ≠ 0) (hg : (D i).legal F) :
    ∀ u v r₀ p, Locked n U o' u p → Locked n T o v p →
      Lift n (units n (p z)) r₀ →
      masked D (fun j => (F j).chord) (w' * w) (E' ∪ E) p i =
        triple n u v r₀ (offset ((D i).sense z U)) := by
  have hi₁ : w' i ≠ 0 := left_ne_zero_of_mul hi
  have hi₂ : w i ≠ 0 := right_ne_zero_of_mul hi
  have h₁ := J.aligned (by omega) i hi₁
  have h₂ := H.aligned (by omega) i hi₂
  obtain ⟨a,b,hs,oa,ob⟩ := h₁.segment
  obtain ⟨c,e,ht,oc,oe⟩ := h₂.segment
  obtain ⟨sc,sz⟩ := hg.orientation h₅ hd hz hall hc
    (J.net (by omega) dl' i hi₁ hs.left) (H.net (by omega) dl i hi₂ ht.left)
  have sb := h₁.sign b hs.right a hs.left
  have se := (h₂.sign e ht.right c ht.left).trans sc.symm
  have ha (u p) (h : Locked n U o' u p) : Lift n (units n (p a)) u := by
    simpa [oa] using h a hs.left
  have hb (u p) (h : Locked n U o' u p) : Lift n (units n (p b)) u := by
    simpa [ob] using h b hs.right
  have hx (v p) (h : Locked n T o v p) : Lift n (units n (p c)) v := by
    simpa [oc] using h c ht.left
  have hy (v p) (h : Locked n T o v p) : Lift n (units n (p e)) v := by
    simpa [oe] using h e ht.right
  let q := fun j => (F j).chord
  have heq (p) : masked D q (w' * w) (E' ∪ E) p i =
      ∏ j ∈ Finset.univ \ (Internal U ∪ Internal T), (D i).factor q p j := by
    simp only [masked,Pi.mul_apply,(J.flag i).resolve_left hi₁,
      (H.flag i).resolve_left hi₂,one_mul,J.removed,H.removed]
  rcases hs.traversal ht hd hz hall hl' hl with ⟨h,k₁,k₂⟩ | ⟨h,k₁,k₂⟩
  · intro u v r₀ p hu hv hw
    have hx' : (D i).sense z U = (D i).rev z := by simp [sense,h,hs.left]
    rw [heq,hx']
    exact hs.final_product ht h₅ hr hd hz hall h k₁ k₂ (ha u p hu) (hb u p hu)
      (hx v p hv) (hy v p hv) hw (J.side a hs.left) (J.side b hs.right)
      (H.side c ht.left) (H.side e ht.right) hc _ rfl sb sc.symm se sz
  · intro u v r₀ p hu hv hw
    have hx' : (D i).sense z U = !((D i).rev z) := by
      simp [sense,h,Finset.disjoint_right.mp hd ht.left]
    rw [heq,hx',Finset.union_comm,← reverse_triple h₅]
    exact ht.final_product hs h₅ hr hd.symm (by rwa [Finset.union_comm])
      (by rwa [Finset.union_comm]) h k₁ k₂ (hx v p hv) (hy v p hv)
      (ha u p hu) (hb u p hu) hw (H.side c ht.left) (H.side e ht.right)
      (J.side a hs.left) (J.side b hs.right) hc _ sc.symm se rfl sb sz

end Polygon.Transfer.Shear.Order
