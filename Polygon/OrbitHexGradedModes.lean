import Polygon.OrbitHexGradedLetters

/-! The translation coefficient is zero by centering.  The remaining
modes occur in four conjugate pairs and one fixed scalar. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark OrbitFactor Dihedral DihedralGroup Module Finset
open scoped ComplexConjugate

lemma phase (a : Z) : ZMod.stdAddChar a =
    (Real.cos (angle (posIdx a)) : ℂ) + Real.sin (angle (posIdx a)) * Complex.I := by
  have he : ((a.val : ℤ) : Z) = a := by simp
  have hv : (posIdx a).val = a.val := rfl
  conv_lhs => rw [← he,ZMod.stdAddChar_coe]
  rw [show 2*(Real.pi:ℂ)*Complex.I*(a.val:ℤ)/(6:ℕ) =
    (angle (posIdx a) : ℂ)*Complex.I by
      rw [angle,hv]
      push_cast
      ring,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

lemma plus_shift (a : Z) (p : Plane) : plus (ortho (r a) p) = ZMod.stdAddChar a * plus p := by
  rw [phase]
  change plus (shift (posIdx a) p) = _
  rw [shift,OrbitMark.rotation_apply,rot_apply]
  apply Complex.ext <;> simp [plus,J,Selection.turn]; ring

lemma coord_rot (a : Z) (x : V) : coord 0 (ρ (r a) x) = ZMod.stdAddChar a * coord (-posIdx a) x := by
  have he := act_apply (r a) x (-posIdx a)
  rw [show perm (r a) (-posIdx a) = 0 by simp [perm]] at he
  change plus ((act (r a) x).val 0) = _
  rw [he,plus_shift,coord_apply]

lemma mode_one : mode 1 = 0 := by
  ext x : 1
  have hs : ∑ i, coord i x = 0 := by
    simp only [coord_apply,← map_sum,x.property.1,map_zero]
  have ht := Equiv.sum_comp ((ZMod.finEquiv 6).symm.toEquiv.trans (Equiv.neg _))
    (fun i => coord i x)
  have hu : ∑ a : Z, coord (-posIdx a) x = 0 := ht.trans hs
  rw [mode_apply]
  simp only [coord_rot,one_mul,← mul_assoc,← AddChar.map_add_eq_mul,neg_add_cancel,
    AddChar.map_zero_eq_one,one_mul,hu,mul_zero,LinearMap.zero_apply]


def Y (j : Var) : Form V :=
  if positive j then mode (wt j) else mirror (V:=V) ρ (mode (-wt j))

lemma cyclic (j : Var) : Cyclic (V:=V) ρ (wt j) (Y j) := by
  rw [Y]
  split
  · exact mode_cyclic _
  · simpa only [neg_neg] using mirror_cyclic (V:=V) ρ (mode_cyclic (-wt j))

lemma zero_ref : mirror (V:=V) ρ (mode 0) = mode 0 :=
  fixed_form (V:=V) ρ (slice_fixed (by decide : 3 ≤ 6)) (mode_cyclic 0)

lemma reflection (j : Var) : Y (σ j) = mirror (V:=V) ρ (Y j) := by
  by_cases h : j = 0
  · subst j
    rw [show σ 0 = 0 by decide,Y,if_pos (by decide),show wt 0 = 0 by decide,zero_ref]
  rw [Y,Y,weight_flip,positive_flip h,neg_neg]
  cases positive j <;> simp only [Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,
    if_false,mirror_twice]

lemma conjugate (j : Var) (x : V) : Y (σ j) x = conj (Y j x) := by
  rw [reflection,Y]
  split
  · exact mode_ref _ _
  · rw [mirror_twice]
    change mode (-wt j) x = conj (mode (-wt j) (ρ (sr 0) x))
    rw [mode_ref,starRingEnd_self_apply]

lemma Y_ref (j : Var) (x : V) : Y j (ρ (sr 0) x) = conj (Y j x) := by
  rw [← conjugate,reflection]
  rfl

end Polygon.Hexagon.Graded

