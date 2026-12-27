import Polygon.OrbitBandContinuous
import Polygon.OrbitBandMirror

/-! # A double residue of the continued physical circuit formula -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology Module Wave OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
open scoped Classical
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {a b c : Fin m} {p : Fin m → ℝ} {u : ℝ}

def retainedWeight (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m))
    (a b c : Fin m) (p : Fin m → ℝ) (j : Fin k) :=
  if (D j).cyclic.survives a b c then
    exterior a b c ((D j).factor (fun i => (F i).chord) p) else 0

theorem double_residue (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : (F a).chord = false) (hb : (F b).chord = false) (hc : (F c).chord = false)
    (hu : Mirror.Generic u)
    (h₁ : units n (p a) = u) (h₂ : units n (p b) = u+1) (h₃ : units n (p c) = u)
    (hp : Outside F D (six a b c) p)
    (hw : ∀ q, RegularAt F D q → BandProof hn hR d (expression D F d q)) :
    BandProof hn hR d (moment (retainedWeight F D a b c p)
      (fun j => (D j).covector F p) d) := by
  let z := fun i => (F i).chord
  let G := fun t s j => (D j).factor z (moving n p b c t s)
  let ξ := fun t s j => (D j).covector F (moving n p b c t s)
  have hv (t s j) := (D j).side_triple (z := z) hab hbc hac ha hb hc h₁ h₂ h₃ t s
  have ht := hp.first h₅ hr
  have h₀ : moving n p b c 0 0 = p := by simp [moving]
  rw [← h₀]
  refine BandProof.cyclic h₅ hr (fun j => (D j).cyclic) hab hbc hac hu G ξ
    (fun t s j => (hv t s j).1) (fun t s j => (hv t s j).2.1)
    (fun t s j => (hv t s j).2.2) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ht] with t h j e he
    have he' : e ∉ ({(a,b),(b,a)} : Finset _) := by
      simp only [six,Finset.mem_insert,Finset.mem_singleton] at he ⊢
      exact fun h => he (h.imp_right Or.inl)
    exact Test.continuous _ _ (h.2 j e he') h₅ b
  · intro j e he
    simp only [G,moving,shift_zero]
    exact Test.continuous _ _ (hp.2 j e he) h₅ c
  · filter_upwards [ht] with t h j x
    exact (D j).continuous_covector F h.1 b x
  · intro j x
    simp only [ξ,moving,shift_zero]
    exact (D j).continuous_covector F hp.1 c x
  · filter_upwards [ht] with t h
    exact (h.second h₅ hr).mono fun s hs => hw _ hs

end Polygon.Transfer.Shear.Order

