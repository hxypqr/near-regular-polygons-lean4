import Polygon.OrbitBandThree
import Polygon.OrbitBandDouble

/-! # Pole avoidance for the last two parameters -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Filter Topology Real Set OrbitMark OrbitMark.Closing
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {U T : Finset (Fin m)} {z : Fin m} {p : Fin m → ℝ} {u : ℝ}

theorem last_avoid (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (hall : insert z (U ∪ T) = Finset.univ) (hp : SmoothAngles p) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
      Outside F D (Internal U ∪ Internal T) (sweep n p T z t s) := by
  have hmem (i : Fin m) (hi : i ≠ z) (ht : i ∉ T) : i ∈ U := by
    have h : i ∈ insert z (U ∪ T) := by rw [hall]; simp
    simpa [hi,ht] using h
  let G := fun i e (x : Fin m → ℝ) => (D i).Test (fun j => (F j).chord) x e
  have htest : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i e, e ∉ Internal U ∪ Internal T →
      (e.1 ∈ T ↔ e.2 ∈ T) → G i e (shift n p z t) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun e => ?_
    by_cases he : e ∈ Internal U ∪ Internal T
    · exact Eventually.of_forall fun _ h => (h he).elim
    by_cases ht : e.1 ∈ T ↔ e.2 ∈ T
    swap
    · exact Eventually.of_forall fun _ _ h => (ht h).elim
    suffices ∀ᶠ t in 𝓝[≠] (0:ℝ), G i e (shift n p z t) from
      this.mono fun _ h _ _ => h
    apply Order.test_shift _ _ h₅ hr
    intro h₁ h₂ heq
    have hne : e.1 ≠ e.2 := by
      intro h
      rw [h] at heq
      have h1 : (1:ZMod r) = 0 := add_left_cancel (heq.trans (add_zero _).symm)
      exact Segment.nonzero (q := 1) (by decide) (by omega : 1 < r) (by simpa using h1)
    exfalso
    apply he
    by_cases h : e.1 ∈ T
    · exact Finset.mem_union_right _ (mem_internal.mpr ⟨h,ht.mp h,hne⟩)
    · exact Finset.mem_union_left _ (mem_internal.mpr
        ⟨hmem _ h₁ h,hmem _ h₂ (mt ht.mpr h),hne⟩)
  filter_upwards [htest,hp.shifted n z] with t ht hs
  refine (hs.slide n T).and (eventually_all.mpr fun i => eventually_all.mpr fun e => ?_)
  by_cases he : e ∈ Internal U ∪ Internal T
  · exact Eventually.of_forall fun _ h => (h he).elim
  exact (Test.slide_avoid h₅ e (T := T) (ht i e he)).mono fun _ h _ => h

theorem lift_regular {t v : ℝ} (h : Lift n (units n t) v) (hu : Mirror.Generic u)
    {j : ℤ} (hj : 8*v = 8*u+j) : sin t ≠ 0 := by
  intro hs
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
  obtain ⟨l,hl⟩ := h
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : units n t = k*(n:ℝ)/2 := by
    rw [← hk,units]
    field_simp
  apply hu (4*k*n-8*l*(n-2)-j)
  unfold M at hl
  push_cast
  linarith


theorem final_regular {o o' : Fin m → ℕ} (hu : Mirror.Generic u)
    (hall : insert z (U ∪ T) = Finset.univ)
    (h₁ : Locked n U o' u p) (h₂ : Locked n T o (u+1) p)
    (h₃ : Lift n (units n (p z)) (u+M n+3/2)) : SmoothAngles p := by
  intro i
  have h : i ∈ insert z (U ∪ T) := by rw [hall]; simp
  simp only [Finset.mem_insert,Finset.mem_union] at h
  rcases h with rfl|h|h
  · apply lift_regular h₃ hu (j := 4*(n:ℤ)+4)
    unfold M
    push_cast
    ring
  · apply lift_regular (h₁ i h) hu (j := 8*(o' i:ℤ))
    push_cast
    ring
  · apply lift_regular (h₂ i h) hu (j := 8+8*(o i:ℤ))
    push_cast
    ring

theorem Locked.move {o : Fin m → ℕ} (h : Locked n T o u p) (hz : z ∉ T)
    (t s : ℝ) : Locked n T o (u+s) (sweep n p T z t s) := by
  intro j hj
  have hne : j ≠ z := by rintro rfl; contradiction
  simp only [sweep,slide,shift,if_neg hne,zero_mul,add_zero,if_pos hj,units_step]
  rw [add_right_comm u s]
  exact (h j hj).add s

end Polygon.Transfer.Shear.Order
