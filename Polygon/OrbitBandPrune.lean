import Polygon.OrbitBandEnds

/-! # The surviving weight of each original cyclic placement -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
open scoped Classical
variable {n m r k d : ℕ} [NeZero r] {O : Order n r (Fin m)} {T : Finset (Fin m)}
    {a b c : Fin m} {offset : Fin m → ℕ} {w : Fin k → ℝ} {D : Fin k → Order n r (Fin m)}

def Joins (O : Order n r (Fin m)) (a : Fin m) (T : Finset (Fin m)) :=
  ∃ j ∈ T, O.cyclic.contact a j = .same

theorem Port.joins (h : O.Port a T b) : O.Joins a T ↔ O.cyclic.contact a b = .same := by
  refine ⟨?_,fun h' => ⟨b,h.1,h'⟩⟩
  rintro ⟨j,hj,he⟩
  rwa [← h.2 j hj (O.cyclic.same.mp he).1]

theorem Port.joins_right (h : O.Port a T b) : O.Joins a T ↔ O.cyclic.contact b a = .same := by
  rw [h.joins,O.cyclic.same,O.cyclic.same]
  unfold Near
  rw [or_comm,eq_comm (a := O.cyclic.sign a)]

def prune (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ)
    (a c : Fin m) (T : Finset (Fin m)) (i : Fin k) :=
  if (D i).Joins a T ∧ (D i).Joins c T then w i else 0

theorem Ports.prune_eq (P : Ports D w a c T) :
    P.junction.retained w = prune D w a c T := by
  funext i
  by_cases hi : w i = 0
  · simp [Junction.retained,prune,hi]
  simp only [Junction.retained,prune,Ports.junction,if_neg hi,
    (P.left i hi).joins,(P.right i hi).joins_right]

def Aligned (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ)
    (T : Finset (Fin m)) (offset : Fin m → ℕ) (d : ℕ) :=
  ∀ i, w i ≠ 0 → (D i).Ends T offset d

theorem Aligned.ports (h : Aligned D w T offset d) (hr : d+3 < r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c) :
    ∃ P : Ports D w a c T, ∀ i, w i ≠ 0 → offset (P.l i) = 0 ∧ offset (P.r' i) = 0 := by
  have hchoose (z : Fin m) (hz : z ∉ T) (i) :
      ∃ j, w i ≠ 0 → (D i).Port z T j ∧ offset j = 0 := by
    by_cases hi : w i = 0
    · exact ⟨z, fun hh => (hh hi).elim⟩
    obtain ⟨j,hj⟩ := (h i hi).port hr hz
    exact ⟨j,fun _ => hj⟩
  choose l hl using hchoose a ha
  choose f hf using hchoose c hc
  refine ⟨⟨l,f,fun i hi => (hl i hi).1,fun i hi => (hf i hi).1,?_⟩,
    fun i hi => ⟨(hl i hi).2,(hf i hi).2⟩⟩
  exact fun i hi h₁ h₂ => ((h i hi).wrap hr ha hc hac
    (hl i hi).1.1 (hf i hi).1.1 h₁ h₂).1

theorem Aligned.extend (h : Aligned D w T offset d) (hr : d+3 < r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c) :
    Aligned D (prune D w a c T) (insert a (insert c T)) (deeper T offset) (d+2) := by
  intro i hi
  unfold prune at hi
  split at hi
  next h' =>
    obtain ⟨b,hb,hl⟩ := h'.1
    obtain ⟨e,he,hj⟩ := h'.2
    have hj' : (D i).cyclic.contact e c = .same := by
      rw [CyclicArms.same] at hj ⊢
      exact ⟨Or.symm hj.1,hj.2.symm⟩
    exact ((h i hi).wrap hr ha hc hac hb he hl hj').2
  next => contradiction

end Polygon.Transfer.Shear.Order

