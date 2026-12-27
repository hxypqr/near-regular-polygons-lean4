import Polygon.OrbitDensityScaledJunction

/-! # Two compressed strings for scaled tests

The induction in OrbitBandIteration, OrbitBandString and OrbitBandDouble
uses the localized junction rule at every compression step. -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology Set OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {a c : Fin m} {p : Fin m → ℝ} {u : ℝ} {w : Fin k → ℝ}
    {T : Finset (Fin m)} {E : Finset (Fin m × Fin m)}

def ScaledCompressed (hn : 3 ≤ n) (hR : Regular n R) (F : Fin m → Label n A)
    (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ) (E : Finset (Fin m × Fin m))
    (d : ℕ) (T : Finset (Fin m)) (offset : Fin m → ℕ) :=
  ∀ u, Mirror.Generic u → ∀ p, Locked n T offset u p → Outside F D E p →
    Process hn hR d (row F D w E d p)

variable {offset : Fin m → ℕ}

theorem ScaledCompressed.start (j : Fin m)
    (h : ∀ p, RegularAt F D p → Process hn hR d (expression D F d p)) :
    ScaledCompressed hn hR F D (fun _ => 1) ∅ d {j} (fun _ => 0) := by
  intro _ _ p _ hp
  unfold row masked
  simpa only [Finset.sdiff_empty,one_mul,expression] using h p hp.regular

theorem ScaledCompressed.extend (H : ScaledCompressed hn hR F D w E d T offset)
    (P : Ports D w a c T) (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
    (za : (F a).chord = false) (zc : (F c).chord = false)
    (zb : ∀ i ∈ T, (F i).chord = false)
    (he : Disjoint E (bridge a c T))
    (ho : ∀ i, w i ≠ 0 → offset (P.l i) = 0 ∧ offset (P.r' i) = 0) :
    ScaledCompressed hn hR F D (P.junction.retained w) (E ∪ bridge a c T) d
      (insert a (insert c T)) (deeper T offset) := by
  intro u hu p hh hp
  have h₁ : Lift n (units n (p a)) u := by simpa [deeper,ha] using hh a (by simp)
  have h₃ : Lift n (units n (p c)) u := by simpa [deeper,hc] using hh c (by simp)
  refine P.scaled_wrap h₅ hr ha hc hac za zc zb he hu h₁ h₃ ?_ hp ?_
  · intro i hi
    have h (j) (hj : j ∈ T) (hz : offset j = 0) : Lift n (units n (p j)) (u+1) := by
      simpa [deeper,hj,hz] using hh j (by simp [hj])
    exact ⟨h _ (P.left i hi).1 (ho i hi).1,h _ (P.right i hi).1 (ho i hi).2⟩
  · apply Eventually.of_forall
    intro t
    filter_upwards [next_generic hu] with s hs
    exact H _ hs _ (hh.inner hc t s)

end Polygon.Transfer.Shear.Order

namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d l : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {a c : Fin m} {w : Fin k → ℝ} {offset : Fin m → ℕ}
    {T : Finset (Fin m)} {E : Finset (Fin m × Fin m)}

namespace StringOf
variable (H : StringOf F D l T offset E w)
include H

theorem scaled_compress (h₅ : 5 ≤ n) (hr : 4 ≤ r) (hl : l+1 < r)
    (hw : ∀ q, RegularAt F D q → Process hn hR d (expression D F d q)) :
    ScaledCompressed hn hR F D w E d T offset := by
  induction H with
  | center j hz => exact ScaledCompressed.start j hw
  | pair H a c ha hc hac za zc ih =>
    obtain ⟨P,hp⟩ := (H.aligned (by omega)).ports (by omega) ha hc hac
    rw [← P.prune_eq]
    exact (ih (by omega)).extend P h₅ hr ha hc hac za zc H.side (H.disjoint ha hc) hp

end StringOf
end Polygon.Transfer.Shear.Order

namespace Polygon.Transfer.Shear.Order
open Real Filter Topology Set OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {a c : Fin m} {p : Fin m → ℝ} {u : ℝ} {w : Fin k → ℝ}
    {T : Finset (Fin m)} {E : Finset (Fin m × Fin m)}


variable {l l' : ℕ} {U : Finset (Fin m)} {off offset : Fin m → ℕ}
  {w' : Fin k → ℝ} {E' : Finset (Fin m × Fin m)}

def ScaledPair (hn : 3 ≤ n) (hR : Regular n R) (F : Fin m → Label n A)
    (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ) (E : Finset (Fin m × Fin m))
    (d : ℕ) (U : Finset (Fin m)) (off : Fin m → ℕ)
    (T : Finset (Fin m)) (offset : Fin m → ℕ) :=
  ∀ u v, Mirror.Generic u → Mirror.Generic v → ∀ p, Locked n U off u p →
    Locked n T offset v p → Outside F D E p → Process hn hR d (row F D w E d p)

theorem ScaledPair.extend (H : ScaledPair hn hR F D w E d U off T offset)
    (hd : Disjoint U T) (hcu : c ∉ U)
    (P : Ports D w a c T) (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
    (za : (F a).chord = false) (zc : (F c).chord = false)
    (zb : ∀ i ∈ T, (F i).chord = false)
    (he : Disjoint E (bridge a c T))
    (ho : ∀ i, w i ≠ 0 → offset (P.l i) = 0 ∧ offset (P.r' i) = 0) :
    ScaledPair hn hR F D (P.junction.retained w) (E ∪ bridge a c T) d U off
      (insert a (insert c T)) (deeper T offset) := by
  intro v u hv hu p hq hh hp
  have h₁ : Lift n (units n (p a)) u := by simpa [deeper,ha] using hh a (by simp)
  have h₃ : Lift n (units n (p c)) u := by simpa [deeper,hc] using hh c (by simp)
  refine P.scaled_wrap h₅ hr ha hc hac za zc zb he hu h₁ h₃ ?_ hp ?_
  · intro i hi
    have h (j) (hj : j ∈ T) (hz : offset j = 0) : Lift n (units n (p j)) (u+1) := by
      simpa [deeper,hj,hz] using hh j (by simp [hj])
    exact ⟨h _ (P.left i hi).1 (ho i hi).1,h _ (P.right i hi).1 (ho i hi).2⟩
  · apply Eventually.of_forall
    intro t
    filter_upwards [next_generic hu] with s hs
    exact H _ _ hv hs _ (hq.freeze hd hcu t s) (hh.inner hc t s)

theorem StringOf.scaled_two (J : StringOf F D l' U off E' w') (H : StringOf F D l T offset E w)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) (hl : l+1 < r) (hl' : l'+1 < r)
    (hd : Disjoint U T)
    (hw : ∀ q, RegularAt F D q → Process hn hR d (expression D F d q)) :
    ScaledPair hn hR F D (w' * w) (E' ∪ E) d U off T offset := by
  induction H with
  | center j hz =>
    have he : w' * (fun _ => 1) = w' := by funext; simp
    rw [he,Finset.union_empty]
    intro u v hu hv p hq _ hp
    exact J.scaled_compress h₅ hr hl' hw u hu p hq hp
  | @pair l T offset E w H a c ha hc hac za zc ih =>
    have hau : a ∉ U := Finset.disjoint_right.mp hd (by simp)
    have hcu : c ∉ U := Finset.disjoint_right.mp hd (by simp)
    have hdt : Disjoint U T := Finset.disjoint_right.mpr fun _ h =>
      Finset.disjoint_right.mp hd (by simp [h])
    have he : Disjoint (E' ∪ E) (bridge a c T) := by
      rw [Finset.disjoint_union_left]
      refine ⟨?_,H.disjoint ha hc⟩
      rw [Finset.disjoint_left]
      intro e he hf
      obtain ⟨h₁,h₂⟩ := J.internal _ he
      have h₃ : e.1 ≠ a := fun h => hau (h ▸ h₁)
      have h₄ : e.2 ≠ a := fun h => hau (h ▸ h₂)
      have h₅ : e.1 ≠ c := fun h => hcu (h ▸ h₁)
      have h₆ : e.2 ≠ c := fun h => hcu (h ▸ h₂)
      simp [bridge,h₃,h₄,h₅,h₆] at hf
      rcases hf with rfl|rfl <;> contradiction
    have hal : Aligned D (w' * w) T offset l := by
      intro i hi
      apply H.aligned (by omega) i
      intro hz
      exact hi (by simp [hz])
    obtain ⟨P,hp⟩ := hal.ports (by omega) ha hc hac
    rw [← prune_mul,← P.prune_eq,← Finset.union_assoc]
    exact (ih (by omega) hdt).extend hdt hcu P h₅ hr ha hc hac za zc H.side he hp

end Polygon.Transfer.Shear.Order
