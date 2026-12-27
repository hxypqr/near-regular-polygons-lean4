import Polygon.OrbitShearRayCuts

/-! Reversing the order of the unfolded endpoint checks gives the
physical trajectory of the reversed word. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {K : Body} {x : space n} {p q : Plane}
  {w : List (Fin n)} {i : Fin n}

lemma Across.reverse (H : Arena x K) (h : Across x p q i) : Across x q p i := by
  have he : reflect x i (reflectSide i x q-p) = q-reflectSide i x p := by
    rw [reflect_sub]
    exact congrArg (fun z => z - reflectSide i x p) (bounce_twice _ _ _)
  obtain ⟨hv,t,ht⟩ := (criterion H _ _ _).mpr h
  have hs := H.reflect_face i (reflectSide i x q-p)
  rw [he,← neg_sub] at hs
  have hl : line q (reflectSide i x p-q) (1-t) =
      reflectSide i x (line p (reflectSide i x q-p) t) := by
    rw [reflect_line, he]
    unfold line
    module
  refine (criterion H _ _ _).mp ⟨?_,1-t,?_⟩
  · rw [map_neg] at hs
    linarith
  · rw [hl,reflect_fixed ht]
    exact ht

lemma Cuts.reverse (H : Arena x K) (h : Cuts x p q w) : Cuts x q p w.reverse := by
  intro a j b he
  have hw := congrArg List.reverse he
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at hw
  have hh := (h _ _ _ hw).reverse H
  rw [List.reverse_reverse] at hh
  exact hh

end Polygon.Transfer.Shear.Billiard
