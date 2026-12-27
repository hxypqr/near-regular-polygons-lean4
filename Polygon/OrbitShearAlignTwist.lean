import Polygon.OrbitShearAlignVaried
import Polygon.OrbitShearAlignPlacement
import Polygon.OrbitShearAlignStrings
import Polygon.OrbitCylinderRow

/-! # Alignment of the actual continued covectors in the inner-twist catalog -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark OrbitMark.Closing Real
variable {n m r k l l' : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {o o' : Fin m → ℕ} {z : Fin m} {p : Fin m → ℝ} {u : ℝ} {hn : 3 ≤ n}

lemma side_identity_of_strip (h₅ : 5 ≤ n) {L : Label n A} (hc : L.chord = false)
    (hs : L.Strip hn) (hu : Mirror.Generic u) {j : ℕ} {t : ℝ}
    (h : Lift n (units n t) (u+j)) : SideIdentity hn L t := by
  have ht := lift_regular h hu (j := 8*(j:ℤ)) (by push_cast;ring)
  have he : units n (π/n+t) = units n t + 1/2 := by
    unfold units
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hf : Lift n (units n (π/n+t)) (u+j+1/2) := by rw [he]; exact h.add _
  have hp := lift_regular hf hu (j := 8*(j:ℤ)+4) (by push_cast;ring)
  exact L.side_row h₅ hn hc hs ht hp

/-- No order-dependent covector identities are needed. Once the angle of
each label is assigned by depth, it suffices to verify the two single
strings and the chord in one common reference frame. -/
theorem StringOf.twist_alignment (J : StringOf F D l' U o' E' w') (H : StringOf F D l T o E w)
    (h₅ : 5 ≤ n) (hl : l+2 < r) (hl' : l'+2 < r)
    (dl : n ∣ l) (dl' : n ∣ l') (hd : Disjoint U T)
    (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (hg : ∀ i, (D i).legal F) (hu : Mirror.Generic u)
    (h₁ : Locked n U o' u p) (h₂ : Locked n T o (u+1) p)
    (hs : ∀ i ∈ U ∪ T, (F i).Strip hn)
    {τ σ : ℕ → ℝ} (hp : ∀ i ∈ U, p i = τ (o' i)) (hq : ∀ i ∈ T, p i = σ (o i))
    {target : space n → ℝ} (ht : ∀ y, closingForm (F z) (p z) y +
      (stringG hn l' 0 τ y + stringG hn l 1 σ y) = target y) :
    ∀ i, surviving D (w' * w) z U i → ∃ P : Placement n, ∀ g, P.Align g →
      ∀ x, (D i).varied F p (specialized F p) x = target (action n g⁻¹ x) := by
  intro i hi
  have hu' : Mirror.Generic (u+1) := by
    intro j hj
    apply hu (j-8)
    push_cast
    linarith
  obtain ⟨a,c,ha,hc'⟩ := J.reference_runs H h₅ hl hl' dl dl' hd hz hall hc i hi (hg i)
  obtain ⟨P,_,hP⟩ := placement_of_frame h₅ ((D i).chordFrame F z) dl
  refine ⟨P,fun g h x => ?_⟩
  rw [hP _ h]
  have hU j hj := side_identity_of_strip h₅ (J.side j hj) (hs j (mem_union_left _ hj)) hu (h₁ j hj)
  have hT j hj := side_identity_of_strip h₅ (H.side j hj) (hs j (mem_union_right _ hj)) hu' (h₂ j hj)
  simp only [varied,LinearMap.sum_apply,LinearMap.comp_apply]
  rw [← hall,sum_insert hz,sum_union hd,closing_term _ hc,
    ha.sum_specialized (hg i) dl' hU hp,hc'.sum_specialized (hg i) dl hT hq,ht]

end Polygon.Transfer.Shear.Order

