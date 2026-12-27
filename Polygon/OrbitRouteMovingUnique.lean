import Polygon.OrbitRouteMovingSeam
import Polygon.OrbitRouteContinue

/-! # An exact collision time is the only ambiguity in reading a ray -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p v x y u u' : Plane} {s t : ℝ} {i : Fin n} {w w' : List (Fin n)}

def SameAt (z : space n) (y : Plane) (w w' : List (Fin n)) :=
  w = w' ∨ ∃ i, y ∈ edge z i ∧ (w = w'++[i] ∨ w' = w++[i])

lemma SameAt.symm (h : SameAt z y w w') : SameAt z y w' w := by
  rcases h with e|⟨i,hi,he⟩
  · exact .inl e.symm
  exact .inr ⟨i,hi,he.symm⟩

lemma SameAt.append (h : SameAt z y w w') (a : List (Fin n)) : SameAt z y (a++w) (a++w') := by
  rcases h with e|⟨i,hi,he⟩
  · exact .inl (by rw [e])
  refine .inr ⟨i,hi,?_⟩
  rw [List.append_assoc,List.append_assoc]
  exact he.imp (congrArg (a++·)) (congrArg (a++·))

lemma PhysicalSweep.zero (h : PhysicalSweep z K p v t w y u) (ht : t = 0) :
    w = [] ∧ y = p ∧ u = v := by
  cases h with
  | straight => simp [line,ht]
  | step hf _ _ tail => linarith [hf.pos,tail.sweep.nonnegative]

lemma PhysicalSweep.terminal_reading
    (hi : ∀ a ∈ Ioo 0 t, line p v a ∈ interior K.pts)
    (hf : Flight K p v s) (he : line p v s ∈ edge z i)
    (h : PhysicalSweep z K (line p v s) (reflect z i v) (t-s) w y u) :
    line p v t = y ∧ SameAt z (line p v t) [] (i::w) := by
  have he' : t = s := le_antisymm
    (le_of_not_gt fun he' => hf.ends.2 (hi s ⟨hf.pos,he'⟩))
    (sub_nonneg.mp h.sweep.nonnegative)
  obtain ⟨rfl,hy,_⟩ := h.zero (sub_eq_zero.mpr he')
  rw [he']
  exact ⟨hy.symm,.inr ⟨i,he,.inr rfl⟩⟩

theorem PhysicalSweep.unique_position (H : Arena z K)
    (h : PhysicalSweep z K p v t w x u) (h' : PhysicalSweep z K p v t w' y u') :
    x = y ∧ SameAt z x w w' := by
  induction h generalizing w' y u' with
  | @straight p v t _ _ hi _ =>
    cases h' with
    | straight => exact ⟨rfl,.inl rfl⟩
    | step hf _ he ht => exact terminal_reading hi hf he ht
  | @step p v x u t s i l hf _ he ht ih =>
    cases h' with
    | straight _ _ hi _ =>
      obtain ⟨he',hh⟩ := terminal_reading hi hf he ht
      rw [← he']
      exact ⟨rfl,hh.symm⟩
    | @step _ _ y u' _ r j k hf' _ he' ht' =>
      have hsr := hf.unique hf'
      subst r
      have hij : i = j := Classical.byContradiction fun hne =>
        (H.hit_strict hne he).ne (H.hit_eq he')
      subst j
      obtain ⟨hx,hh⟩ := ih ht'
      exact ⟨hx,hh.append [i]⟩

end Polygon.Transfer.Shear.Billiard

