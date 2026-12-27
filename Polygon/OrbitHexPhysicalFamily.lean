import Polygon.OrbitHexPhysicalPlacement
import Polygon.OrbitHexPhysicalReverse
import Polygon.OrbitHexPhysicalEntries

/-! The explicit circuit family.  Each of the two representatives is
transported by twelve dihedral placements and then traversed in both
orientations.  Neither the invariance of the weights nor the first
variations is assumed. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

variable {b : ℕ} (hb : 0 < b)

def order48 : Fin 48 ≃ Bool × Fin 24 := Fintype.equivOfCardEq (by simp)

private def index : Fin 24 ≃ Group × Bool :=
  Fintype.equivOfCardEq (by simp [Group,DihedralGroup.card])

def direction : Fin 24 ≃ Group × Bool := index.trans (Equiv.swap (index 0) (1,false))

lemma direction_zero : direction 0 = (1,false) := Equiv.swap_apply_left _ _

def oriented (o : Bool) (j : Fin 24) : Circuit 6 3 :=
  let D := placed hb o (direction j).1
  if (direction j).2 then backwards D else D

lemma oriented_zero (o : Bool) : oriented hb o 0 = circuit hb o := by
  simp only [oriented,direction_zero,Bool.false_eq_true,if_false,placed_one]

lemma oriented_weight (o : Bool) (j : Fin 24) :
    (oriented hb o j).W = (circuit hb o).W := by
  unfold oriented
  dsimp only
  split
  · rw [backwards_weight,placed_weight]
  · exact placed_weight _ _ _

lemma oriented_length (o : Bool) (j : Fin 24) (x : space 6) :
    totalLength (oriented hb o j).legs x =
    totalLength (legs hb o) (action 6 (direction j).1⁻¹ x) := by
  let g := (direction j).1
  have he : act g (action 6 g⁻¹ x) = x := by
    change (action 6 g * action 6 g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have h := placed_length hb o g (action 6 g⁻¹ x)
  rw [he] at h
  unfold oriented
  dsimp only
  split
  · rw [backwards_length]; exact h
  · exact h

def midpoint (D : Circuit 6 3) (L : ℝ) : D.Cover L where
  count := 1
  weight _ _ := 1
  cut _ _ i := (D.legs i).length 0 / 2
  unity _ _ := by simp
  active _ _ _ _ i := by constructor <;> linarith [D.length_pos i]

def baseLength (b : ℕ) := √(radicand 17) + √(radicand 24) + √3*√(radicand b)

def family : CircuitFamily 6 3 48 where
  order := by decide
  L := baseLength b
  pos := add_pos (add_pos (rad_pos _) (rad_pos _)) (mul_pos (by positivity) (rad_pos _))
  circuits i := oriented hb (order48 i).1 (order48 i).2
  common i := by rw [oriented_length,map_zero]; exact legs_length hb _
  cover _ := midpoint _ _

lemma family_eq (o : Bool) (j : Fin 24) :
    (family hb).circuits (order48.symm (o,j)) = oriented hb o j := by
  simp only [family,Equiv.apply_symm_apply]

lemma family_weight (o : Bool) (j : Fin 24) :
    (family hb).W (order48.symm (o,j)) = (family hb).W (order48.symm (o,0)) := by
  rw [CircuitFamily.W,CircuitFamily.W,family_eq,family_eq,oriented_weight,oriented_weight]

lemma family_variation (o : Bool) (j : Fin 24) :
    (family hb).first (order48.symm (o,j)) =
      ((family hb).first (order48.symm (o,0))).comp (action 6 (direction j).1⁻¹) := by
  ext x
  let g := (direction j).1⁻¹
  have he : (fun t : ℝ => (family hb).length (order48.symm (o,j)) (t • x)) =
      (fun t : ℝ => (family hb).length (order48.symm (o,0)) (t • action 6 g x)) := by
    funext t
    rw [CircuitFamily.length,CircuitFamily.length,family_eq,family_eq,oriented_zero,
      oriented_length,map_smul]
    rfl
  have h := (family hb).lengths (by decide) (order48.symm (o,j)) x
  rw [he] at h
  exact h.unique ((family hb).lengths (by decide) (order48.symm (o,0)) (action 6 g x))

def pair : Hexagon.Pair 6 where
  family := family hb
  order := order48
  sameWeight := family_weight hb
  sameVariation o j := ⟨_,family_variation hb o j⟩

lemma pair_matches : Matches hb (pair hb) := by
  intro o
  change (family hb).circuits (order48.symm (o,0)) = _
  rw [family_eq,oriented_zero]

theorem pair_honeycomb : (pair hb).Honeycomb b := honeycomb hb (pair_matches hb)

theorem pair_variation (o : Bool) : (pair hb).ξ o = row b o := variation hb (pair_matches hb) o

def pairs (i : Fin 12) := pair (trials_pos i)

end Polygon.Hexagon.Physical

