import Polygon.OrbitShearRecutHit

/-! # The local folding chart from static trapezoid incidence -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real Billiard Transfer.Ray
open scoped Classical
variable {n : ℕ} [NeZero n] {K : Body} {x y : ℝ} {C D : Cell n}

namespace Tiling

/-- A physical position and velocity representing a cut inside an
arbitrary one of the admissible rooms for the left port. -/
def state (T : Tiling n K) (x y : ℝ) (C : Cell n) (p v : Plane) : Prop :=
  ∃ (Q : Route C (y/x)) (F : Room), T.has C.j Q.a F ∧
    p = F.locate 0 Q.u ∧ v = F.speed x y

lemma pass (T : Tiling n K) (H : Arena (0 : OrbitMark.space n) K)
    (hx : 0 < x) (hi : ¬C.begins ∨ ¬C.ends)
    {Q : Route C (y/x)} {F : Room} (hF : T.has C.j Q.a F) {R : Plane → Plane → Prop}
    (out : ∀ G : Room, T.has C.j Q.b G → R (G.locate (width n C.j) Q.v) (G.speed x y)) :
    Passage n K (F.locate 0 Q.u) (F.speed x y) (width n C.j/x) R := by
  rcases Q.path with ⟨hbit,hz⟩|⟨hbit,s,hs,hu,hv,hz⟩
  · left
    have he : line (F.locate 0 Q.u) (F.speed x y) (width n C.j/x) =
        F.locate (width n C.j) Q.v := by
      rw [Room.travel,zero_add,div_mul_cancel₀ _ hx.ne',
        show width n C.j/x*y = y/x*width n C.j by ring,hz,add_sub_cancel]
    rw [Run,he]
    have h₁ := Q.lower
    have h₂ : |Q.v| ≤ half n C.j (!Q.a) := by rw [hbit];exact Q.upper
    have h₃ : |Q.u| < half n C.j Q.a ∨ |Q.v| < half n C.j (!Q.a) := by
      rcases hi with hi|hi
      · exact .inl (Q.left_inside hi)
      · exact .inr (by rw [hbit];exact Q.right_inside hi)
    exact ⟨div_pos C.width_pos hx,T.left hF h₁,T.right hF h₂,T.across hF h₁ h₂ h₃,
      out F (by rwa [← hbit])⟩
  · have h₂ : |Q.v| ≤ half n C.j Q.a := by simpa [hbit] using Q.upper
    rw [hbit] at out
    exact T.bounce H hx hF C.width_pos Q.lower h₂ hs hu hv hz out

theorem charts (hn : 5 ≤ n) (hK : Regular n K) (T : Tiling n K) : LocalCharts n K := by
  intro x y hx _
  have H := regular (show 3 ≤ n by omega) hK
  refine ⟨T.state x y,?_,?_,?_⟩
  · intro C hi _ hs
    obtain ⟨Q⟩ := Cell.routes hn hs
    obtain ⟨F,hF⟩ := T.exists_room C.valid Q.a
    have he : |Q.u| = half n C.j Q.a := by simpa [hi] using Q.enter
    obtain ⟨i,hp,ha⟩ := T.initial hF he
    exact ⟨i,_,ha x y,Q,F,hF,hp.symm,rfl⟩
  · intro C D p v h _ hs hv
    obtain ⟨Q,F,hF,rfl,rfl⟩ := hv
    apply T.pass H hx (.inr h.strict.1) hF (Q := Q)
    intro G hG
    have he := Q.leave
    rw [if_neg h.strict.1] at he
    obtain ⟨R⟩ := Cell.routes hn hs
    have hf := R.enter
    rw [if_neg h.strict.2] at hf
    rw [he.1] at hG
    obtain ⟨J,hJ,hp,hv⟩ := T.joins h hG
    have hd : T.state x y D (J.locate 0 D.u) (J.speed x y) :=
      ⟨R,J,by rwa [hf.1],by rw [hf.2],rfl⟩
    rw [he.2,hp]
    rcases hv with ⟨h₁,h₂⟩|⟨i,h₁,h₂⟩
    · exact .inl ⟨h₁,by rw [h₂];exact hd⟩
    · exact .inr ⟨i,h₁,by rw [h₂];exact hd⟩
  · intro C p v hi he _ hv
    obtain ⟨Q,F,hF,rfl,rfl⟩ := hv
    apply T.pass H hx (.inl hi) hF (Q := Q)
    intro G hG
    exact T.final hG (by simpa [he] using Q.leave)

theorem physical (hn : 5 ≤ n) (hK : Regular n K) (read : Reads n K)
    (T : Tiling n K) {P : Piece n}
    (ht : ∀ L ∈ P.start :: P.rest, L.word = [] ∨ Trajectory K L 0) :
    (canonical hn).available P :=
  local_physical hn hK read (T.charts hn hK) ht

end Tiling
end Polygon.Transfer.Shear.Axis.Strips

