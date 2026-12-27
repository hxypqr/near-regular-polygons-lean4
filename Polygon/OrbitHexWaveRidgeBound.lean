import Polygon.OrbitHexWaveRidge
import Polygon.OrbitHexWaveBessel

/-! Application of Schur and Bessel estimates to angular strips
at the scale h^(7/16). -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory Tail Filter
open scoped InnerProductSpace

namespace Ridge
variable {h a C : ℝ} {K : Point → Point → ℂ}

lemma rows (H : Ridge K h a C) (hh : 0 < h) (hc : 0 < C) :
    Rows volume K (C^3*a) :=
  ⟨H.measurable.aestronglyMeasurable,fun x => (H.row hh hc x).1,
    fun y => (H.swap.row hh hc y).1,fun x => (H.row hh hc x).2,
    fun y => (H.swap.row hh hc y).2⟩

lemma squares (H : Ridge K h a C) (hh : 0 < h) (hc : 0 < C) (x : Point) :
    MemLp (K x) 2 volume ∧
    (∫ y, ‖K x y‖^2) ≤ C/h * H.outgoing.weight x * (C^3*a) := by
  have hm : StronglyMeasurable (K x) := H.measurable.of_uncurry_left
  obtain ⟨hi,hb⟩ := H.row hh hc x
  have hle (y : Point) : ‖K x y‖^2 ≤ C/h * H.outgoing.weight x * ‖K x y‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (H.uniform hh hc x y) (norm_nonneg _)
  have hu := hi.const_mul (C/h * H.outgoing.weight x)
  have hs : Integrable (fun y => ‖K x y‖^2) :=
    hu.mono' (hm.norm.fun_pow 2).aestronglyMeasurable
      (ae_of_all _ (fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hle y))
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hs,
    (integral_mono hs hu hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) (H.outgoing.small _).1)

lemma total (H : Ridge K h a C) (hh : 0 < h) (hc : 0 < C) (ha : 0 < a) :
    Integrable (fun x => ∫ y, ‖K x y‖^2) ∧
    (∫ x, ∫ y, ‖K x y‖^2) ≤ C^6 * a^2 / h := by
  have hi := (H.outgoing.integ.const_mul (C/h)).mul_const (C^3*a)
  have hm : AEStronglyMeasurable (fun x => ∫ y, ‖K x y‖^2) volume :=
    (H.measurable.norm.fun_pow 2).aestronglyMeasurable.integral_prod_right'
  have hu : Integrable (fun x => ∫ y, ‖K x y‖^2) := by
    refine hi.mono' hm ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (H.squares hh hc x).2
  refine ⟨hu,(integral_mono hu hi (fun x => (H.squares hh hc x).2)).trans ?_⟩
  rw [integral_mul_const,integral_const_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (H.outgoing.mass hc.le) (by positivity)) (by positivity)).trans (le_of_eq ?_)
  ring

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {I J : F →ₗᵢ[ℂ] LpSpace (volume : Measure Point)} {D : Operators F}

theorem operator (H : Ridge K h (h^((7:ℝ)/16)) C) (hh : 0 < h) (hc : 0 < C)
    (hd : Realized I J D K) : ‖D‖ ≤ C^3 * h^((7:ℝ)/16) :=
  hd.norm (H.rows hh hc) (by positivity)

theorem hilbert (H : Ridge K h (h^((7:ℝ)/16)) C) (hh : 0 < h) (hc : 0 < C)
    (hd : Realized I J D K) (b : HilbertBasis ℕ ℂ F) :
    ∃ A : HS, Entries b D A ∧ ‖A‖ ≤ C^3 * h^(-(1:ℝ)/16) := by
  obtain ⟨hi,hb⟩ := H.total hh hc (by positivity)
  obtain ⟨A,hA,hB⟩ := hd.matrix b (fun x => (H.squares hh hc x).1) hi
  refine ⟨A,hA,le_of_sq_le_sq ((hB.trans hb).trans (le_of_eq ?_)) (by positivity)⟩
  rw [mul_pow,← pow_mul,← Real.rpow_mul_natCast hh.le,← Real.rpow_mul_natCast hh.le]
  rw [mul_div_assoc,← Real.rpow_sub_one hh.ne']
  norm_num

end Ridge
end Polygon.Hexagon.Packet.Strict
