import Polygon.OrbitBandLifts

/-! # Product at the two ends of a compressed string -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {a b c : Fin m} {p : Fin m → ℝ} {T : Finset (Fin m)}
    {O : Order n r (Fin m)} {z : Fin m → Bool}

omit [NeZero n] in
theorem Port.rev_weight (h : O.Port c T b) (hc : c ∉ T)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) {v w : ℝ}
    (hz : z b = false) (hz' : z c = false)
    (hv : units n (p b) = v) (hw : units n (p c) = w) :
    ∏ e ∈ links c T, O.factor z p e = Contact.factor n v w (O.cyclic.contact b c) := by
  rw [h.product hc _ (fun e he => by simp [factor,he]),mul_comm]
  obtain ⟨he,hf⟩ := O.side_pair hz hz' hv hw
  rw [he,hf]
  exact O.cyclic.pair hr h₅ _ _ _ _

variable {D : Fin k → Order n r (Fin m)} {w : Fin k → ℝ}

structure Ports (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ)
    (a c : Fin m) (T : Finset (Fin m)) where
  l : Fin k → Fin m
  r' : Fin k → Fin m
  left : ∀ j, w j ≠ 0 → (D j).Port a T (l j)
  right : ∀ j, w j ≠ 0 → (D j).Port c T (r' j)
  outside : ∀ j, w j ≠ 0 → (D j).cyclic.contact a (l j) = .same →
    (D j).cyclic.contact (r' j) c = .same → (D j).cyclic.contact a c = .absent

def Ports.junction (P : Ports D w a c T) : Junction (Fin k) where
  uv i := if w i = 0 then .absent else (D i).cyclic.contact a (P.l i)
  vw i := (D i).cyclic.contact (P.r' i) c
  uw i := (D i).cyclic.contact a c
  outside := by
    intro i h
    split at h
    · contradiction
    · exact P.outside i (by assumption) h

def masked (D : Fin k → Order n r (Fin m)) (z : Fin m → Bool) (w : Fin k → ℝ)
    (E : Finset (Fin m × Fin m)) (p : Fin m → ℝ) (i : Fin k) :=
  w i * ∏ e ∈ Finset.univ \ E, (D i).factor z p e

lemma separate_bridge {E : Finset (Fin m × Fin m)} (he : Disjoint E (bridge a c T))
    (G : Fin m × Fin m → ℝ) :
    ∏ e ∈ Finset.univ \ E, G e =
      (∏ e ∈ bridge a c T, G e) * ∏ e ∈ Finset.univ \ (E ∪ bridge a c T), G e := by
  have hs : bridge a c T ⊆ Finset.univ \ E := fun e h =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_right.mp he h⟩
  have hf := Finset.prod_sdiff (f := G) hs
  rw [mul_comm,← hf]
  congr 2
  ext
  simp [not_or]

omit [NeZero n] in
theorem Ports.initial (P : Ports D w a c T) (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
    (za : z a = false) (zc : z c = false) (zb : ∀ i ∈ T, z i = false)
    {E : Finset (Fin m × Fin m)} (he : Disjoint E (bridge a c T))
    {u t s : ℝ} (h₁ : Lift n (units n (p a)) u) (h₂ : ∀ i, w i ≠ 0 →
      Lift n (units n (p (P.l i))) (u+1+s) ∧ Lift n (units n (p (P.r' i))) (u+1+s))
    (h₃ : Lift n (units n (p c)) (u+t)) :
    masked D z w E p =
      P.junction.initial n u t s (masked D z w (E ∪ bridge a c T) p) := by
  funext i
  by_cases hi : w i = 0
  · simp [masked,Junction.initial,hi]
  have hl := P.left i hi
  have hj := P.right i hi
  obtain ⟨hl₁,hl₂⟩ := (D i).side_pair (p := p) za zc rfl rfl
  simp only [masked,Junction.initial,junction,if_neg hi]
  rw [separate_bridge he,split_bridge ha hc hac,
    hl.contact_weight ha h₅ hr za (zb _ hl.1) rfl rfl,
    hj.rev_weight hc h₅ hr (zb _ hj.1) zc rfl rfl,
    hl₁,hl₂,(D i).cyclic.pair hr h₅,
    h₁.factor h₅ (h₂ i hi).1,(h₂ i hi).2.factor h₅ h₃,h₁.factor h₅ h₃]
  ring

end Polygon.Transfer.Shear.Order
