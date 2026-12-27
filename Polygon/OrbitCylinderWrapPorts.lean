import Polygon.OrbitCylinderWrapFull

/-! # Reading the physical transition across either kind of vertical port -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
open scoped Classical
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F : Room}
    {s u v x y z : ℝ} {i : Fin n} {R : Plane → Plane → Prop}

variable {C D : Cell n}

def state (x y : ℝ) (C : Cell n) (p v : Plane) : Prop :=
  ∃ F : Room, Has n C.j C.left F ∧ p = F.locate 0 C.u ∧ v = F.speed x y

omit [NeZero n] in
lemma route (hn : 5 ≤ n) (hx : 0 < x) (h : C.crosses x y) :
    ∃ (s : ℝ) (b : Bool) (v : ℝ) (m : ℕ), switch s ∧ Arrives C b v ∧
      turns C.left m = b ∧ y/x*width n C.j = v-C.u+s*m*pitch n C.j ∧
      (m = 0 ∨ -s*v < half n C.j (!b)) := by
  obtain ⟨s,m,hs,hb,hz⟩ := count hx h
  have ha : Arrives C C.right C.v := by
    unfold Arrives
    split
    · rw [C.out_right]
      assumption
    · exact ⟨rfl,rfl⟩
  obtain ⟨b,v,k,hk⟩ := choose_exit hn hs hb ha hz
  exact ⟨s,b,v,k,hs,hk⟩

lemma next_port (hn : 5 ≤ n) (H : Arena (0 : space n) K) (h : C.follows D)
    (hv : Arrives C b v) (hF : Has n C.j b F) (x y : ℝ) :
    Exit n K (state x y D) (F.locate (width n C.j) v) (F.speed x y) := by
  rw [Arrives,if_neg h.strict.1] at hv
  obtain ⟨rfl,rfl⟩ := hv
  obtain ⟨G,hG,hp,hs⟩ := hF.joins hn H h
  have hd : state x y D (G.locate 0 D.u) (G.speed x y) := ⟨G,hG,rfl,rfl⟩
  rw [hp]
  rcases hs with ⟨h₁,h₂⟩|⟨i,h₁,h₂⟩
  · exact .inl ⟨h₁,by rw [h₂];exact hd⟩
  · exact .inr ⟨i,h₁,by rw [h₂];exact hd⟩

lemma terminal_port (hn : 5 ≤ n) (he : C.ends) (hv : Arrives C b v)
    (hF : Has n C.j b F) (x y : ℝ) :
    Terminal n (F.locate (width n C.j) v) (F.speed x y) := by
  rw [Arrives,if_pos he] at hv
  exact hF.last hn hv

end Polygon.Transfer.Shear.Axis.Strips.Wrap
