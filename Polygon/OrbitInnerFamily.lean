import Polygon.OrbitBandFirstOnly
import Polygon.OrbitInnerSpecial
import Polygon.OrbitInnerResidues
import Polygon.OrbitWordParamCosWindows

/-! # Continuation from physical large integer twists to the first-cylinder rows -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing
variable {n m r k l l' : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {F G : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {o o' : Fin m → ℕ} {z : Fin m} {p : Fin m → ℝ} {u : ℝ}

def specialized (F : Fin m → Label n A) (p : Fin m → ℝ) (i : Fin m) :=
  if (F i).chord then 1 else Label.special n (p i)

theorem StringOf.relabel (H : StringOf F D l T o E w) {y : Fin m → ℝ}
    (h : ∀ i, (F i).MatchesAt (G i) (y i)) : StringOf G D l T o E w := by
  induction H with
  | center j hz => exact .center j ((h j).1.symm.trans hz)
  | pair H a c ha hc hac za zc ih =>
    exact .pair ih a c ha hc hac ((h a).1.symm.trans za) ((h c).1.symm.trans zc)

theorem legal.relabel {O : Order n r (Fin m)} (H : O.legal F) {y : Fin m → ℝ}
    (h : ∀ i, (F i).MatchesAt (G i) (y i)) : O.legal G := by
  intro j
  have hh := H j
  have h₁ (i) := (h i).1
  have h₂ (i) := (h i).2.1
  simp only [← h₁,← h₂]
  exact hh

theorem specialized_ne (h₅ : 5 ≤ n) (hu : Mirror.Generic u)
    (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (h₁ : Locked n U o' u p) (h₂ : Locked n T o (u+1) p) :
    ∀ i, specialized F p i ≠ 0 := by
  intro i
  unfold specialized
  split
  · exact one_ne_zero
  next h =>
    have hi : i ∈ insert z (U ∪ T) := by rw [hall]; simp
    simp only [Finset.mem_insert,Finset.mem_union] at hi
    rcases hi with rfl | hi | hi
    · contradiction
    · exact Label.special_ne h₅ hu _ (h₁ _ hi)
    · apply Label.special_ne h₅ hu (1+o i)
      simpa [add_assoc] using h₂ i hi

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
def IntegerTwists (hn : 3 ≤ n) (hR : Regular n R) (F : Fin m → Label n A)
    (D : Fin k → Order n r (Fin m)) (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (hk : 0 < k) (hg : ∀ i, (D i).legal F) :=
  ∃ B : ℕ, ∀ x : Fin m → ℝ, (∀ i, ∃ b : ℕ, B ≤ b ∧ x i = (b:ℝ)⁻¹) →
    ∃ G : Fin m → Label n A, ∃ hm : ∀ i, (F i).MatchesAt (G i) (x i),
      (∀ i, (G i).First) ∧
      Approximate G D hn hR h₅ (by omega) hk (fun i => (hg i).relabel hm)

theorem StringOf.inner_result (J : StringOf F D l' U o' E' w') (H : StringOf F D l T o E w)
    (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hr : 4 ≤ r) (hl : l+2 < r) (hl' : l'+2 < r)
    (dl : n ∣ l) (dl' : n ∣ l') (hd : Disjoint U T)
    (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (hg : ∀ i, (D i).legal F) (hu : Mirror.Generic u)
    (h₁ : Locked n U o' u p) (h₂ : Locked n T o (u+1) p)
    (h₃ : Lift n (units n (p z)) (u+M n+3/2)) (hk : 0 < k)
    (hw : IntegerTwists hn hR F D h₅ hr hk hg) (d : ℕ) {target : space n → ℝ}
    (hocc : ∃ i, surviving D (w' * w) z U i)
    (hplace : ∀ i, surviving D (w' * w) z U i → ∃ P : Placement n, ∀ g, P.Align g →
      ∀ x, (D i).varied F p (specialized F p) x = target (action n g⁻¹ x)) :
    Nonempty (BandResidues hn hR d u target) := by
  obtain ⟨B,hB⟩ := hw
  have hy := specialized_ne h₅ hu hall hc h₁ h₂
  refine inner_residues (T := T) (final_regular hu hall h₁ h₂ h₃) hocc hplace
    (J.inner_approach H h₅ hr hl hl' dl dl' hd hz hall hc hg hu h₁ h₂ h₃ B _ hy ?_)
  intro y h
  obtain ⟨G,hm,hM,hprop⟩ := hB y h
  exact ⟨G,hm,(J.relabel hm).two (H.relabel hm) h₅ hr (by omega) (by omega) hd
    (hprop.band_first h₆ hM d)⟩

end Polygon.Transfer.Shear.Order
