import Polygon.OrbitBandString

/-! # Two disjoint mirror strings in one trace -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology Set OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {a c : Fin m} {p : Fin m → ℝ} {u : ℝ} {w : Fin k → ℝ}
    {T : Finset (Fin m)} {E : Finset (Fin m × Fin m)}


variable {l l' : ℕ} {U : Finset (Fin m)} {off offset : Fin m → ℕ}
  {w' : Fin k → ℝ} {E' : Finset (Fin m × Fin m)}

def Double (hn : 3 ≤ n) (hR : Regular n R) (F : Fin m → Label n A)
    (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ) (E : Finset (Fin m × Fin m))
    (d : ℕ) (U : Finset (Fin m)) (off : Fin m → ℕ)
    (T : Finset (Fin m)) (offset : Fin m → ℕ) :=
  ∀ u v, Mirror.Generic u → Mirror.Generic v → ∀ p, Locked n U off u p →
    Locked n T offset v p → Outside F D E p → BandProof hn hR d (row F D w E d p)

omit [NeZero n] in
theorem Locked.freeze (H : Locked n U off u p) (hd : Disjoint U T)
    (hc : c ∉ U) (t s : ℝ) : Locked n U off u (sweep n p T c t s) := by
  intro j hj
  have hne : j ≠ c := by rintro rfl; contradiction
  simp [sweep,slide,shift,hne,Finset.disjoint_left.mp hd hj,H j hj]

theorem Double.extend (H : Double hn hR F D w E d U off T offset)
    (hd : Disjoint U T) (hcu : c ∉ U)
    (P : Ports D w a c T) (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
    (za : (F a).chord = false) (zc : (F c).chord = false)
    (zb : ∀ i ∈ T, (F i).chord = false)
    (he : Disjoint E (bridge a c T))
    (ho : ∀ i, w i ≠ 0 → offset (P.l i) = 0 ∧ offset (P.r' i) = 0) :
    Double hn hR F D (P.junction.retained w) (E ∪ bridge a c T) d U off
      (insert a (insert c T)) (deeper T offset) := by
  intro v u hv hu p hq hh hp
  have h₁ : Lift n (units n (p a)) u := by simpa [deeper,ha] using hh a (by simp)
  have h₃ : Lift n (units n (p c)) u := by simpa [deeper,hc] using hh c (by simp)
  refine P.wrap h₅ hr ha hc hac za zc zb he hu h₁ h₃ ?_ hp ?_
  · intro i hi
    have h (j) (hj : j ∈ T) (hz : offset j = 0) : Lift n (units n (p j)) (u+1) := by
      simpa [deeper,hj,hz] using hh j (by simp [hj])
    exact ⟨h _ (P.left i hi).1 (ho i hi).1,h _ (P.right i hi).1 (ho i hi).2⟩
  · apply Eventually.of_forall
    intro t
    filter_upwards [next_generic hu] with s hs
    exact H _ _ hv hs _ (hq.freeze hd hcu t s) (hh.inner hc t s)

omit [NeZero n] in
lemma prune_mul :
    prune D (w' * w) a c T = w' * prune D w a c T := by
  funext i
  simp only [prune,Pi.mul_apply,mul_ite,mul_zero]

theorem StringOf.two (J : StringOf F D l' U off E' w') (H : StringOf F D l T offset E w)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) (hl : l+1 < r) (hl' : l'+1 < r)
    (hd : Disjoint U T)
    (hw : ∀ q, RegularAt F D q → BandProof hn hR d (expression D F d q)) :
    Double hn hR F D (w' * w) (E' ∪ E) d U off T offset := by
  induction H with
  | center j hz =>
    have he : w' * (fun _ => 1) = w' := by funext; simp
    rw [he,Finset.union_empty]
    intro u v hu hv p hq _ hp
    exact J.compress h₅ hr hl' hw u hu p hq hp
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
