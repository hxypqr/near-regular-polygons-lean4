import Polygon.OrbitHexCoverage

/-! Actual complex coordinates of the nine-dimensional marked slice.
The first coordinate at vertex zero is decomposed under rotations, and
reflection gives its conjugate. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark OrbitFactor Dihedral DihedralGroup Module Finset
open scoped ComplexConjugate

abbrev V := ↥(space 6)
abbrev Z := ZMod 6
abbrev D := DihedralGroup 6
abbrev Var := Fin 9
abbrev W := List Var
abbrev ρ := action 6

def plus : Plane →ₗ[ℝ] ℂ where
  toFun p := (p 0 : ℂ) + Complex.I * p 1
  map_add' p q := by simp; ring
  map_smul' r p := by simp [Complex.real_smul]; ring

def coord (j : Fin 6) : Form V := plus.comp (read j).toLinearMap

lemma coord_apply (j : Fin 6) (x : V) : coord j x = plus (x.val j) := rfl

def mode (w : Z) : Form V := (6:ℂ)⁻¹ • ∑ a : Z,
  ZMod.stdAddChar (w * (-a)) • ((coord 0).comp (ρ (r a)))

lemma mode_apply (w : Z) (x : V) :
    mode w x = (6:ℂ)⁻¹ * ∑ a : Z, ZMod.stdAddChar (w * (-a)) * coord 0 (ρ (r a) x) := by
  simp only [mode,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,LinearMap.comp_apply]

lemma mode_cyclic (w : Z) : Cyclic (V:=V) ρ w (mode w) := by
  intro b x
  rw [mode_apply,mode_apply,mul_left_comm (ZMod.stdAddChar _)]
  apply congrArg ((6:ℂ)⁻¹ * ·)
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ (fun a => ?_)
  change _ = ZMod.stdAddChar (w*b) * (ZMod.stdAddChar (w * (-(a+b))) *
    coord 0 (ρ (r (a+b)) x))
  rw [← Module.End.mul_apply,← map_mul,r_mul_r,← mul_assoc,← AddChar.map_add_eq_mul,
    ← mul_add,show b + -(a+b) = -a by abel]

lemma mode_sum (x : V) : ∑ w : Z, mode w x = coord 0 x := by
  simp only [mode_apply]
  rw [← mul_sum,sum_comm]
  simp only [← sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 6),
    neg_eq_zero,Nat.cast_ite,Nat.cast_zero,ZMod.card,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,r_zero,map_one,Module.End.one_apply]
  norm_num
  ring

lemma coord_ref (i : Fin 6) (x : V) : coord (-i) (ρ (sr 0) x) = conj (coord i x) := by
  have he := act_apply (sr (0 : Z)) x i
  rw [show perm (sr (0 : Z)) i = -i by simp [perm,posIdx]] at he
  change plus ((act (sr (0 : Z)) x).val (-i)) = conj (plus (x.val i))
  rw [he]
  have ho : ortho (sr (0 : Z)) (x.val i) = reflection (x.val i) := by
    change reflection (ortho (1 : D) (x.val i)) = _
    rw [ortho_one]
  rw [ho,reflection_apply]
  simp [plus]

lemma coord_zero_ref (x : V) : coord 0 (ρ (sr 0) x) = conj (coord 0 x) := by
  simpa only [neg_zero] using coord_ref 0 x

lemma mode_ref (w : Z) (x : V) : mode w (ρ (sr 0) x) = conj (mode w x) := by
  rw [mode_apply,mode_apply,map_mul,map_inv₀,map_ofNat,map_sum]
  apply congrArg ((6:ℂ)⁻¹ * ·)
  refine Fintype.sum_equiv (Equiv.neg Z) _ _ (fun a => ?_)
  change _ = conj (ZMod.stdAddChar (w * (- -a)) * coord 0 (ρ (r (-a)) x))
  rw [map_mul (starRingEnd ℂ),neg_neg,← coord_zero_ref,Dihedral.commute (V:=V) ρ,neg_neg,mul_neg]
  rw [AddChar.map_neg_eq_conj]

end Polygon.Hexagon.Graded

