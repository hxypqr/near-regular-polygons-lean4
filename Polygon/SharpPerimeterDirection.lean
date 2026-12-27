import Polygon.SharpPerimeterRoots
import Polygon.BridgeChord
import Polygon.TailArcPerimeter

/-! # The scaled second Fourier direction on the actual vertex slice -/
noncomputable section
namespace Polygon.Sharp.Perimeter
open Filter Topology Finset Real
open scoped ContDiff ComplexConjugate

open OrbitMark

variable {n : ℕ} [NeZero n]

def point : ℂ →ₗ[ℝ] Plane where
  toFun z := !₂[z.re,z.im]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

def χ (i : Fin n) : ℂ := Complex.exp (↑(angle i) * Complex.I)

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

def direction (hn : 3 ≤ n) (z : ℂ) : space n :=
  displacement hn ((radius n:ℂ)*z)

lemma point_norm (z : ℂ) : ‖point z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [point,Fin.sum_univ_two,sq_abs]
  ring

omit [NeZero n] in
lemma vertex_formula (i : Fin n) : vertex n i = point ((radius n:ℂ) * χ i) := by
  rw [vertex_coords]
  ext j
  fin_cases j <;> simp [point,χ]

omit [NeZero n] in
lemma chi_turn (i : Fin n) : χ i = turn n ^ i.val := by
  rw [χ,angle,turn,half,←Complex.exp_nat_mul,←Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma direction_vertex (hn : 3 ≤ n) (z : ℂ) (s : ℝ) (i : Fin n) :
    Tail.Fan.displaced (s • direction hn z) i =
    point ((radius n:ℂ) * (χ i + s*z*(χ i)^2)) := by
  rw [Tail.Fan.displaced,vertex_formula,map_smul]
  change point _ + s • point (χ i^2 * (radius n * z)) = _
  rw [←map_smul,←map_add,Complex.real_smul]
  congr 1
  ring

lemma direction_side (hn : 3 ≤ n) (z : ℂ) (s : ℝ) (i : Fin n) :
    dist (Tail.Fan.displaced (s • direction hn z) i)
      (Tail.Fan.displaced (s • direction hn z) (i+1)) =
    ‖1+(s:ℂ)*(turn n ^ i.val * ((1+turn n)*z))‖ := by
  have hu := Chord.side hn i
  rw [vertex_formula,vertex_formula,dist_eq_norm,←map_sub,point_norm] at hu
  have he : χ (1:Fin n) = turn n := by
    rw [chi_turn,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),pow_one]
  rw [direction_vertex,direction_vertex,dist_eq_norm,←map_sub,point_norm]
  conv_rhs => rw [←one_mul (‖_‖),←hu,←norm_mul]
  rw [chi_add,he,←chi_turn]
  congr 1
  ring

end Polygon.Sharp.Perimeter
