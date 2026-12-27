import Polygon.OrbitHexPhysicalBack

/-! All dihedral placements, their angular factors, and their marked
lengths. The axis change for a reflection is verified at every joint. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer DihedralGroup Finset

variable {b : ℕ} (hb : 0 < b) (o : Bool) (g : Group)

def placedLegs : Fin 3 → Leg 6 := fun i => place g (legs hb o i)

lemma place_alpha (i : Fin 3) :
    alpha (placedLegs hb o g) i =
      look (perm g (legs hb o i).start) (ortho g (incoming (legs hb o (i-1)))) := by
  rw [alpha,placedLegs,placedLegs,place_in]
  rfl

lemma place_beta (i : Fin 3) :
    betaRay (placedLegs hb o g) i =
      look (perm g (legs hb o i).start) (ortho g (outgoing (legs hb o i))) := by
  rw [betaRay,placedLegs,place_out]
  rfl

lemma placedA (i : Fin 3) :
    alpha (placedLegs hb o g) i ∈ Set.Ioo (0:ℝ) (wedge 6) ∧
      z 6 (alpha (placedLegs hb o g) i) = z 6 (alpha (legs hb o) i) := by
  rw [place_alpha]
  cases g with
  | r m =>
    rw [look_r]
    exact ⟨(strict hb o i).left,rfl⟩
  | sr m =>
    rw [look_sr]
    change mirrorA (legs hb o) i ∈ _ ∧ z 6 (mirrorA (legs hb o) i) = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
    · rw [mirror_a₀,z_b₂,z_a₀]
      exact ⟨inside_b₂ _ _,by cases o <;> rfl⟩
    · rw [mirror_a₁,z_b₀,z_a₁]
      exact ⟨inside_b₀ _ _,rfl⟩
    · rw [mirror_a₂,z_b₁,z_a₂]
      exact ⟨inside_b₁ _ _,rfl⟩

lemma placedB (i : Fin 3) :
    betaRay (placedLegs hb o g) i ∈ Set.Ioo (0:ℝ) (wedge 6) ∧
      z 6 (betaRay (placedLegs hb o g) i) = z 6 (betaRay (legs hb o) i) := by
  rw [place_beta]
  cases g with
  | r m =>
    rw [look_r]
    exact ⟨(strict hb o i).right,rfl⟩
  | sr m =>
    rw [look_sr]
    change mirrorB (legs hb o) i ∈ _ ∧ z 6 (mirrorB (legs hb o) i) = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
    · rw [mirror_b₀,z_a₁,z_b₀]
      exact ⟨inside_a₁ _ _,rfl⟩
    · rw [mirror_b₁,z_a₂,z_b₁]
      exact ⟨inside_a₂ _ _,rfl⟩
    · rw [mirror_b₂,z_a₀,z_b₂]
      exact ⟨inside_a₀ _ _,by cases o <;> rfl⟩

lemma z_sum (i : Fin 3) : 1 < z 6 (alpha (legs hb o) i) + z 6 (betaRay (legs hb o) i) := by
  have hy := Y_bounds hb
  have hx := X_lower (by decide : 0 < 17)
  have hx' := X_lower (by decide : 0 < 24)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · rw [z_a₀,z_b₀]; split <;> linarith
  · rw [z_a₁,z_b₁]; exact two_large
  · rw [z_a₂,z_b₂]; split <;> linarith

def placed : Circuit 6 3 where
  legs := placedLegs hb o g
  joins i := congrArg (perm g) ((circuit hb o).joins i)
  strict i := by
    obtain ⟨ha,ha'⟩ := placedA hb o g i
    obtain ⟨hb',hb''⟩ := placedB hb o g i
    apply joint_of_z ha hb'
    rw [ha',hb'']
    exact z_sum hb o i

lemma circuit_ext {D E : Circuit 6 3} (h : D.legs = E.legs) : D = E := by
  cases D; cases E
  congr

lemma placed_one : placed hb o 1 = circuit hb o := by
  apply circuit_ext
  funext i
  exact place_one _

lemma placed_length (x : space 6) :
    totalLength (placed hb o g).legs (act g x) = totalLength (legs hb o) x := by
  simp only [totalLength,placed,placedLegs,place_length]

lemma placed_weight : (placed hb o g).W = (circuit hb o).W := by
  have hh : (placed hb o g).hits = (circuit hb o).hits := by
    simp only [Circuit.hits,placed,placedLegs,place,List.length_map,circuit]
  have ha (i : Fin 3) : diffraction 6 (alpha (placed hb o g).legs i)
      (betaRay (placed hb o g).legs i) = diffraction 6 (alpha (legs hb o) i)
        (betaRay (legs hb o) i) := by
    apply mul_right_cancel₀ (sub_pos.mpr (z_sum hb o i)).ne'
    have h := joint rfl ((placed hb o g).strict i)
    change diffraction 6 (alpha (placedLegs hb o g) i) (betaRay (placedLegs hb o g) i) *
      (z 6 (alpha (placedLegs hb o g) i) + z 6 (betaRay (placedLegs hb o g) i) - 1) = _
      at h
    -- Keep both sides in the same coordinate frame.
    change _ = √(z 6 (alpha (placedLegs hb o g) i)) * √(z 6 (betaRay (placedLegs hb o g) i)) /
      wedge 6 at h
    rw [(placedA hb o g i).2,(placedB hb o g i).2] at h
    exact h.trans (joint rfl (strict hb o i)).symm
  rw [Circuit.W,Circuit.W,hh]
  congr 1
  apply prod_congr rfl
  intro i _
  have h := place_length g (legs hb o i) 0
  rw [map_zero] at h
  rw [ha]
  exact congrArg (fun t => diffraction 6 (alpha (legs hb o) i)
    (betaRay (legs hb o) i) / √t) h

end Polygon.Hexagon.Physical

