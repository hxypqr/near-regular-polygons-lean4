import Polygon.OrbitWordParamConeSlotPrepared

/-! # Signed direct words with exact time and frequency normalization -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}


def signed {ι : Type} (L : ι → Beam N) (W : ι → Slab) (z : space N) (h : ℝ)
    (T : ι → ℝ) (l : ι → Image) (i : ι) (x y : Plane) (q : ℝ) :=
  sign (l i) * (L i).pulse (l i) (W i) z x y h q (T i)

lemma weight_bound {c : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (k m : ℕ) (u v a : ℂ) (he : a ≠ 0 → ‖u-v‖ ≤ c*h^(k+m)) :
    ‖a * ((↑(2*π*h):ℂ)⁻¹)^m * u - a * ((↑(2*π*h):ℂ)⁻¹)^m * v‖ ≤ ‖a‖ * (c*h^k) := by
  by_cases h₀ : a = 0
  · simp [h₀]
  rw [←mul_sub,norm_mul,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),inv_pow,
    inv_mul_le_iff₀ (by positivity : 0 < (2*π*h)^m)]
  refine (he h₀).trans ?_
  rw [pow_add,←mul_assoc,mul_comm]
  have hs : h ≤ 2*π*h := le_mul_of_one_le_left hh.le (by linarith [pi_gt_three])
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hs m) (by positivity)

lemma weighted_integral {Ω : Type} [MeasureSpace Ω] {a f g : Ω → ℂ} {M c : ℝ} (ha : Integrable a)
    (hm : (∫ z, ‖a z‖) ≤ M) (hf : Integrable f) (hg : Integrable g)
    (hc : 0 ≤ c) (hh : 0 < h) (k : ℕ) (he : ∀ z, ‖f z - g z‖ ≤ ‖a z‖ * (c*h^k)) :
    ‖(∫ z, f z) - (∫ z, g z)‖ ≤ M*c*h^k := by
  rw [←integral_sub hf hg]
  refine (norm_integral_le_of_norm_le (ha.norm.mul_const (c*h^k))
    (Eventually.of_forall he)).trans ?_
  rw [integral_mul_const,mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

end Beam

end Polygon.Transfer.NormalForm.Sectors
