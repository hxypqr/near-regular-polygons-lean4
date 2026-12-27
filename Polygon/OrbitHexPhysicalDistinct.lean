import Polygon.OrbitHexPhysicalFamily

/-! The 48 indexed circuits are distinct even before introducing any
spectral or arithmetic hypotheses. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

variable {b : ℕ} (hb : 0 < b)

include hb in
lemma Y_lt_half : Y b < 1/2 := by
  have hc := (C_bounds hb).1
  have hn := Hexagon.normalized b
  have h : 0 < 3-4*S b^2 := by nlinarith
  have hs : S b < 0 := by
    rw [S]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) (by exact_mod_cast hb))
      (rad_pos b)
  rw [← poly_S,poly]
  linarith [mul_neg_of_neg_of_pos hs h]

lemma identify_group : ∀ g h : Group, perm g 0 = perm h 0 → perm g 1 = perm h 1 → g = h := by
  decide

lemma placed_distinct {o p : Bool} {g h : Group} (he : placed hb o g = placed hb p h) :
    o = p ∧ g = h := by
  have h₀ := congrArg (fun D : Circuit 6 3 => (D.legs 0).start) he
  have h₁ := congrArg (fun D : Circuit 6 3 => (D.legs 1).start) he
  refine ⟨?_,identify_group g h h₀ h₁⟩
  have ha : z 6 (alpha (legs hb o) 0) = z 6 (alpha (legs hb p) 0) :=
    (placedA hb o g 0).2.symm.trans
      ((congrArg (fun D : Circuit 6 3 => z 6 (alpha D.legs 0)) he).trans (placedA hb p h 0).2)
  rw [z_a₀,z_a₀] at ha
  cases o <;> cases p <;> simp at ha ⊢ <;> linarith [Y_lt_half hb]

lemma backwards_twice (D : Circuit 6 3) : backwards (backwards D) = D := by
  apply circuit_ext
  funext i
  simp only [backwards,revLegs,show -(-i-1)-1=i by abel,rev,List.reverse_reverse]

lemma crossing_count (o : Bool) (g : Group) :
    ((placed hb o g).legs 0).word.length = 24*17-1 := by
  change ((w01 17).map (face g)).length = _
  rw [List.length_map,w01,aux01,List.length_tail,repeat_length]
  rfl

lemma reversed_count (o : Bool) (g : Group) :
    ((backwards (placed hb o g)).legs 0).word.length = 48*b-1 := by
  change ((w20 b o).map (face g)).reverse.length = _
  rw [List.length_reverse,List.length_map,w20_length]

lemma no_reverse (o p : Bool) (g h : Group) : placed hb o g ≠ backwards (placed hb p h) := by
  intro he
  have hu := congrArg (fun D : Circuit 6 3 => (D.legs 0).word.length) he
  change ((placed hb o g).legs 0).word.length = ((backwards (placed hb p h)).legs 0).word.length at hu
  rw [crossing_count,reversed_count] at hu
  omega

theorem oriented_distinct {o p : Bool} {j k : Fin 24} (he : oriented hb o j = oriented hb p k) :
    o = p ∧ j = k := by
  unfold oriented at he
  dsimp only at he
  split at he <;> rename_i hj <;> split at he <;> rename_i hk
  · have ht := congrArg backwards he
    rw [backwards_twice,backwards_twice] at ht
    obtain ⟨h₁,h₂⟩ := placed_distinct hb ht
    exact ⟨h₁,direction.injective (Prod.ext h₂ (hj.trans hk.symm))⟩
  · exact False.elim (no_reverse hb _ _ _ _ he.symm)
  · exact False.elim (no_reverse hb _ _ _ _ he)
  · obtain ⟨h₁,h₂⟩ := placed_distinct hb he
    exact ⟨h₁,direction.injective (Prod.ext h₂ (by cases h : (direction j).2 <;>
      cases h' : (direction k).2 <;> simp_all))⟩

theorem distinct : Function.Injective (family hb).circuits := by
  intro i j h
  obtain ⟨ho,hj⟩ := oriented_distinct hb
    (show oriented hb (order48 i).1 (order48 i).2 = oriented hb (order48 j).1 (order48 j).2 from h)
  exact order48.injective (Prod.ext ho hj)

end Polygon.Hexagon.Physical

