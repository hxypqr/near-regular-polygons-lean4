import Polygon.OrbitBandOutside

/-! # Recovering the three angular interactions in a moving mirror triple -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    (O : Order n r (Fin m)) {z : Fin m → Bool} {a b c : Fin m}
    {p : Fin m → ℝ} {u v : ℝ}

omit [NeZero n] in
theorem side_pair (ha : z a = false) (hb : z b = false)
    (hu : units n (p a) = u) (hv : units n (p b) = v) :
    O.cyclic.OnSide n (O.factor z p) a b u v := by
  simp only [OnSide,factor,CyclicArms.edge,x,y,ha,hb,hu,hv,xArg,yArg,cyclic,Bool.false_eq_true,
    ↓reduceIte,and_self]

lemma units_step (q t : ℝ) : units n (q + step n*t) = units n q + t := by
  change (q+step n*t)/step n = q/step n+t
  rw [add_div,mul_div_cancel_left₀ _ (step_pos n).ne']

def moving (n : ℕ) (p : Fin m → ℝ) (b c : Fin m) (t s : ℝ) :=
  shift n (shift n p c t) b s

lemma side_triple (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : z a = false) (hb : z b = false) (hc : z c = false)
    (h₁ : units n (p a) = u) (h₂ : units n (p b) = u+1) (h₃ : units n (p c) = u)
    (t s : ℝ) :
    O.cyclic.OnSide n (O.factor z (moving n p b c t s)) a b u (u+1+s) ∧
    O.cyclic.OnSide n (O.factor z (moving n p b c t s)) b c (u+1+s) (u+t) ∧
    O.cyclic.OnSide n (O.factor z (moving n p b c t s)) a c u (u+t) := by
  have hu : units n (moving n p b c t s a) = u := by simp [moving,shift,hab,hac,h₁]
  have hv : units n (moving n p b c t s b) = u+1+s := by
    simp [moving,shift,hbc,units_step,h₂]
  have hw : units n (moving n p b c t s c) = u+t := by
    simp [moving,shift,hbc.symm,units_step,h₃]
  exact ⟨O.side_pair ha hb hu hv,O.side_pair hb hc hv hw,O.side_pair ha hc hu hw⟩

variable {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}

theorem Outside.first (h : Outside F D (six a b c) p) (h₅ : 5 ≤ n) (hr : 4 ≤ r) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Outside F D {(a,b),(b,a)} (shift n p c t) := by
  apply h.insert h₅ hr c
  intro e he h₁ h₂
  simp only [six,Finset.mem_insert,Finset.mem_singleton] at he ⊢
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact (h₂ rfl).elim
  · exact (h₁ rfl).elim
  · exact (h₂ rfl).elim
  · exact (h₁ rfl).elim

theorem Outside.second (h : Outside F D {(a,b),(b,a)} p) (h₅ : 5 ≤ n) (hr : 4 ≤ r) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), RegularAt F D (shift n p b s) := by
  refine (h.insert (H := ∅) h₅ hr b ?_).mono (fun _ h => h.regular)
  intro e he h₁ h₂
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact (h₂ rfl).elim
  · exact (h₁ rfl).elim

end Polygon.Transfer.Shear.Order
