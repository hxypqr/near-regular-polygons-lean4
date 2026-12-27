import Polygon.OrbitShearRecutForm

/-! # Quantitative reduction to a single geometric re-cut

No finiteness of the length spectrum or discreteness of the unfolding
is assumed. The only re-cut needed is in the narrowing half-plane,
on segments whose word has at least one proper collision. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Billiard
variable {n : ℕ} [NeZero n] {K : Body} {L : Leg n} {x y : ℝ}

/-- Geometric one-step property. A straight segment of the re-cut
table must fold either to a billiard trajectory or to a direct chord.
This involves neither the atlas nor any finiteness assumption. -/
def Recut (n : ℕ) [NeZero n] (K : Body) : Prop :=
  ∀ {L : Leg n} {x y : ℝ}, Trajectory K L 0 → L.word ≠ [] → Framed L x y →
    0 < x → Twist.c n*x/2 ≤ y →
      ∃ M : Leg n, Framed M x (y-Twist.c n*x) ∧ (M.word = [] ∨ Trajectory K M 0)

lemma Recut.iterate (hn : 5 ≤ n) (h : Recut n K) (ht : Trajectory K L 0)
    (hf : Framed L x y) (hx : 0 < x) (k : ℕ)
    (hk : -(Twist.c n*x/2) ≤ y - k*(Twist.c n*x)) :
    (canonical hn).has x y ∨
      ∃ M : Leg n, Framed M x (y - k*(Twist.c n*x)) ∧ Trajectory K M 0 := by
  induction k generalizing L y with
  | zero => exact .inr ⟨L,by simpa using hf,ht⟩
  | succ k ih =>
    have hp := mul_pos (Twist.trig_pos hn).2.2.2 hx
    push_cast at hk
    have he : y - ((k:ℝ)+1)*(Twist.c n*x) = y-Twist.c n*x - k*(Twist.c n*x) := by ring
    have h₁ : Twist.c n*x/2 ≤ y := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp.le]
    by_cases hw : L.word = []
    · exact .inl ((hf.equiv hn).mp (direct_available hn hw))
    obtain ⟨M,hm,hu⟩ := h ht hw hf hx h₁
    have hb : (canonical hn).has x (y-Twist.c n*x) → (canonical hn).has x y := by
      intro ha
      simpa using Atlas.twists (canonical_reflects hn) ha 1
    rcases hu with hw|ht
    · exact .inl (hb ((hm.equiv hn).mp (direct_available hn hw)))
    rw [he] at hk
    rcases ih ht hm hk with ha|ha
    · exact .inl (hb ha)
    · right
      push_cast
      rwa [he]

theorem canonical_trajectory (hn : 5 ≤ n) (hK : Regular n K) (h : Recut n K)
    (ht : Trajectory K L 0) : (canonical hn).available (Piece.single L) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((L.length 0)^2)
  induction m generalizing L with
  | zero =>
    rw [Nat.cast_zero] at hm
    exact False.elim ((sq_nonneg _).not_gt hm)
  | succ m ih =>
    by_cases h₀ : L.length 0 < 2
    · exact direct_available hn (direct hn hK ht h₀)
    by_cases hw : L.word = []
    · exact direct_available hn hw
    obtain ⟨x,y,k,hf,hx,_,hs,hl⟩ := reflecting_frame hn hK ht hw
    apply (hf.equiv hn).mpr
    rcases h.iterate hn ht hf hx k (abs_le.mp hs).1 with ha|⟨M,hg,hv⟩
    · exact ha
    rw [hg.metric] at hl
    rw [Nat.cast_succ] at hm
    have hq : (M.length 0)^2 < m := by nlinarith [le_of_not_gt h₀]
    have ha := (hg.equiv hn).mp (ih hv hq)
    simpa only [mul_assoc,sub_add_cancel] using Atlas.twists (canonical_reflects hn) ha k

theorem canonical_physical (hn : 5 ≤ n) (hK : Regular n K) (h : Recut n K)
    {P : Piece n} (ht : ∀ L ∈ P.start :: P.rest, L.word = [] ∨ Trajectory K L 0) :
    (canonical hn).available P := by
  apply canonical_available hn
  intro L hL
  exact (ht L hL).elim (direct_available hn) (canonical_trajectory hn hK h)

end Polygon.Transfer.Shear.Axis

