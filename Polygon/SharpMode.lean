import Polygon.OrbitMarkAction

/-! # The second Fourier mode and its half-step rotation

This real two-dimensional family lies in the marked slice. The two
unit directions are separated already by the largest first variation
of a vertex radius, so no identification of the optimal registration
with a particular dihedral permutation is needed. -/

noncomputable section
namespace Polygon.Sharp
open OrbitMark Real DihedralGroup

variable {n : ℕ} [NeZero n]

private def point : ℂ →ₗ[ℝ] Plane where
  toFun z := !₂[z.re,z.im]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private def χ (i : Fin n) : ℂ := Complex.exp (↑(angle i) * Complex.I)

private lemma chi_zero : χ (0:Fin n) = 1 := by simp [χ,angle]

omit [NeZero n] in
private lemma chi_add (i j : Fin n) : χ (i+j) = χ i * χ j := by
  unfold χ
  rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  apply Complex.ext <;> simp only [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    (angle_add i j).1,(angle_add i j).2]

private lemma primitive (hn : 3 ≤ n) : IsPrimitiveRoot (χ (1:Fin n)) n := by
  rw [χ,angle,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),Nat.cast_one,mul_one,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,
    div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)

private lemma chi_sum (hn : 3 ≤ n) (k : ℕ) (hk : 0 < k) (hk' : k < n) :
    ∑ i : Fin n, χ i ^ k = 0 := by
  have hne : χ (1:Fin n)^k ≠ 1 := fun h =>
    (not_le.mpr hk') (Nat.le_of_dvd hk (((primitive hn).pow_eq_one_iff_dvd k).mp h))
  have h : ∑ i : Fin n, χ (1+i)^k = ∑ i : Fin n, χ i^k :=
    Equiv.sum_comp (Equiv.addLeft 1) (fun i : Fin n => χ i^k)
  simp only [chi_add,mul_pow,← Finset.mul_sum] at h
  exact (mul_eq_zero.mp (show (χ (1:Fin n)^k - 1) * ∑ i : Fin n, χ i^k = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hne)

omit [NeZero n] in
private lemma shift_point (i : Fin n) (a : ℂ) :
    shift i (point a) = point (χ i * a) := by
  rw [shift,OrbitMark.rotation_apply,rot_apply]
  ext j
  fin_cases j <;> simp [point,χ,J,Selection.turn]
  ring

private lemma reference (i : Fin n) : vertex n i = shift i (vertex n 0) := by
  rw [shift_vertex,add_zero]

private lemma radial (i : Fin n) (a : ℂ) :
    inner ℝ (vertex n i) (point (χ i ^ 2 * a)) = radius n * (χ i * a).re := by
  rw [reference i, sq, mul_assoc, ← shift_point, LinearIsometryEquiv.inner_map_map]
  simp [vertex_coords,angle,point,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

private lemma tangential (i : Fin n) (a : ℂ) :
    inner ℝ (J (vertex n i)) (point (χ i ^ 2 * a)) = radius n * (χ i * a).im := by
  rw [reference i, sq, mul_assoc, ← shift_point, ← shift_J, LinearIsometryEquiv.inner_map_map]
  simp [vertex_coords,angle,point,PiLp.inner_apply,Fin.sum_univ_two,J,Selection.turn,mul_comm]

private def displacement (hn : 3 ≤ n) : ℂ →ₗ[ℝ] space n where
  toFun a := ⟨WithLp.toLp 2 (fun i => point (χ i^2*a)), by
    constructor
    · change ∑ i : Fin n, point (χ i ^ 2 * a) = 0
      rw [← map_sum,← Finset.sum_mul,chi_sum hn 2 (by decide) (by omega),zero_mul,map_zero]
    · change ∑ i : Fin n, inner ℝ (J (vertex n i)) (point (χ i ^ 2 * a)) = 0
      simp only [tangential, ← Finset.mul_sum,← Complex.im_sum,← Finset.sum_mul]
      have h : ∑ i : Fin n, χ i = 0 := by simpa using chi_sum hn 1 (by decide) (by omega)
      simp [h]⟩
  map_add' x y := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change point (χ i^2*(x+y)) = point (χ i^2*x) + point (χ i^2*y)
    rw [mul_add,map_add]
  map_smul' r x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change point (χ i^2*(r • x)) = r • point (χ i^2*x)
    rw [mul_smul_comm,map_smul]

private lemma cyclic (hn : 3 ≤ n) (a : ℂ) :
    displacement hn ((χ (1:Fin n))⁻¹*a) =
      action n (r (ZMod.finEquiv n 1)) (displacement hn a) := by
  let g := r (ZMod.finEquiv n 1)
  apply Subtype.ext
  apply PiLp.ext
  intro j
  obtain ⟨i,rfl⟩ := (perm g).surjective j
  change point (χ (perm g i)^2*((χ (1:Fin n))⁻¹*a)) =
    (act g (displacement hn a)).val (perm g i)
  rw [act_apply]
  have hg : perm g i = 1+i := by simp [g,perm,posIdx]
  rw [hg,chi_add]
  change _ = shift (posIdx (ZMod.finEquiv n 1)) (point (χ i^2*a))
  rw [show posIdx (ZMod.finEquiv n 1) = (1:Fin n) by simp [posIdx],shift_point]
  apply congrArg point
  have h : χ (1:Fin n) ≠ 0 := Complex.exp_ne_zero _
  field_simp

omit [NeZero n] in
private lemma chi_pow (i : Fin n) : χ i ^ n = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt i.isLt)
  rw [χ,angle,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,Complex.ofReal_natCast,← Complex.exp_nat_mul,
    show (n:ℂ) * (2 * π * (i.val:ℂ) / n * Complex.I) = i.val * (2*π*Complex.I) by field_simp,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

private lemma half_step :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i : Fin n, (χ i * z).re < 1 := by
  let z := Complex.exp (↑(π/(n:ℝ)) * Complex.I)
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hz : z ^ n = -1 := by
    unfold z
    rw [← Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast,
      show (n:ℂ) * (π / (n:ℂ) * Complex.I) = π * Complex.I by field_simp,
      Complex.exp_pi_mul_I]
  have hu : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨z,hu,fun i => ?_⟩
  have hw : ‖χ i * z‖ = 1 := by rw [norm_mul,hu,mul_one,χ,Complex.norm_exp_ofReal_mul_I]
  apply lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq hw)
  intro he
  have he' : (χ i*z).im = 0 := by
    have hs := Complex.normSq_eq_norm_sq (χ i*z)
    rw [Complex.normSq_apply,he,hw] at hs
    nlinarith
  have hx : χ i*z = 1 := Complex.ext he he'
  have ht := congrArg (fun t : ℂ => t^n) hx
  rw [mul_pow,chi_pow,hz,one_mul,one_pow] at ht
  norm_num at ht

theorem mode (hn : 3 ≤ n) :
    ∃ (φ : ℂ →ₗ[ℝ] space n) (ζ z : ℂ) (g : DihedralGroup n),
      IsPrimitiveRoot ζ n ∧ ‖z‖ = 1 ∧ (∀ a, φ (ζ*a) = action n g (φ a)) ∧
      ∀ i : Fin n, inner ℝ (vertex n i) (read i (φ z)) <
        inner ℝ (vertex n 0) (read 0 (φ 1)) := by
  obtain ⟨z,hz,he⟩ := half_step (n:=n)
  refine ⟨displacement hn,_,z,_,(primitive hn).inv,hz,cyclic hn,fun i => ?_⟩
  change inner ℝ (vertex n i) (point (χ i^2*z)) <
    inner ℝ (vertex n 0) (point (χ (0:Fin n)^2*1))
  rw [radial,radial,chi_zero,one_mul,Complex.one_re]
  exact mul_lt_mul_of_pos_left (he i) (radius_pos hn)

end Polygon.Sharp
