import Polygon.OrbitBandShift

/-! # Reintroducing one label of a singular mirror string -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Set Filter Topology OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
namespace Order
variable (O : Order n r (Fin m)) (c : Fin m → Bool)

def Test (p : Fin m → ℝ) (e : Fin m × Fin m) :=
  O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2 →
    SafeJoint n (step n*O.y c p e.1) (step n*O.x c p e.2)

theorem test_shift (h₅ : 5 ≤ n) (hr : 4 ≤ r) (p : Fin m → ℝ) (i : Fin m)
    (e : Fin m × Fin m) (ht : e.1 ≠ i → e.2 ≠ i → O.Test c p e) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), O.Test c (shift n p i t) e := by
  by_cases he : O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2
  swap
  · exact Eventually.of_forall fun _ h => (he h).elim
  have hne : e.1 ≠ e.2 := by
    intro h
    rw [h] at he
    have h0 : (1 : ZMod r) = 0 := add_left_cancel (he.trans (add_zero _).symm)
    have h1 := (ZMod.natCast_eq_zero_iff 1 r).mp (by simpa using h0)
    have := Nat.le_of_dvd Nat.one_pos h1
    omega
  let x := step n*O.y c p e.1
  let y := step n*O.x c p e.2
  let a : ℝ := if e.1 = i then step n else 0
  let b : ℝ := if e.2 = i then step n else 0
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℝ), SafeJoint n (x+a*t) (y+b*t) := by
    have hs := (step_pos n).ne'
    by_cases h₁ : e.1 = i
    · have h₂ : e.2 ≠ i := fun h => hne (h₁.trans h.symm)
      exact pair_avoid h₅ x y a b (by simp [a,b,h₁,h₂,hs]) (by simp [a,b,h₁,h₂,hs])
    by_cases h₂ : e.2 = i
    · exact pair_avoid h₅ x y a b (by simp [a,b,h₁,h₂,hs]) (by simp [a,b,h₁,h₂,hs])
    simp only [a,b,if_neg h₁,if_neg h₂,zero_mul,add_zero]
    exact Eventually.of_forall fun _ => ht h₁ h₂ he
  filter_upwards [hh] with t h
  intro _
  unfold Order.y Order.x shift
  rw [(arg_shift _ _ _ _ _).2,(arg_shift _ _ _ _ _).1]
  exact h

theorem SmoothAngles.shifted {p : Fin m → ℝ} (h : SmoothAngles p) (n : ℕ) (i : Fin m) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), SmoothAngles (shift n p i t) := by
  apply eventually_all.mpr
  intro j
  have hg : ContinuousAt (fun t => sin (shift n p i t j)) 0 := by unfold shift; fun_prop
  exact (hg.eventually_ne (by simpa using h j)).filter_mono nhdsWithin_le_nhds

variable (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m))

def Outside (E : Finset (Fin m × Fin m)) (p : Fin m → ℝ) :=
  SmoothAngles p ∧ ∀ l e, e ∉ E → (D l).Test (fun i => (F i).chord) p e

variable {F D} {E H : Finset (Fin m × Fin m)} {p : Fin m → ℝ}

theorem Outside.insert (h : Outside F D E p) (h₅ : 5 ≤ n) (hr : 4 ≤ r) (i : Fin m)
    (hi : ∀ e ∈ E, e.1 ≠ i → e.2 ≠ i → e ∈ H) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Outside F D H (shift n p i t) := by
  refine (h.1.shifted n i).and ?_
  apply eventually_all.mpr
  intro l
  apply eventually_all.mpr
  intro e
  by_cases he : e ∈ H
  · exact Eventually.of_forall fun _ h => (h he).elim
  have ht := (D l).test_shift (fun j => (F j).chord) h₅ hr p i e
    (fun h₁ h₂ => h.2 l e fun hh => he (hi e hh h₁ h₂))
  exact ht.mono fun _ h _ => h

theorem Outside.regular (h : Outside F D ∅ p) : RegularAt F D p :=
  ⟨h.1,fun l e => h.2 l e (Finset.notMem_empty e)⟩

end Order
end Polygon.Transfer.Shear

