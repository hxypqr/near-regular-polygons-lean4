import Polygon.TailResidue
import Polygon.TailColumns

/-! # Spectral identity for the resolvent-square contour -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

variable {v : ℂ} {a t H : ℝ}

lemma laplace_entry (ht : 0 < t) (hv : OnRay v) (ha : a ≠ 0) :
    v * laplace ht hv.1 (entry hv a) = Complex.exp ((-t*a : ℝ):ℂ) * moment v a 2 t := by
  change v * (∫ s in Ioi (0:ℝ), weight t v s * entry hv a s) = _
  rw [moment,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have hh : Complex.exp ((-t*a : ℝ):ℂ) * phase v a t s = weight t v s := by
    rw [phase,weight,← Complex.exp_add]
    unfold shift
    push_cast
    congr 1
    ring
  dsimp only
  rw [entry_apply hv ha,← hh,pole]
  ring

theorem contour_column (ht : 0 < t) (ha : a ≠ 0) :
    contour ht (column a) = (2*Complex.I) * Complex.exp ((-t*a:ℝ):ℂ) * jump a 2 t := by
  change (2*Complex.I) * (lo * laplace ht lo_re (entry lo_on a) -
    hi * laplace ht hi_re (entry hi_on a)) = _
  rw [laplace_entry ht lo_on ha,laplace_entry ht hi_on ha,jump]
  ring

theorem spectral_atom (ht : 0 < t) {x : ℝ} (hx : x ≠ H) :
    transform ht H (column (x-H)) =
      Complex.ofReal (4*π*t * (if H < x then exp (-t*x) else 0)) := by
  have hn := sub_ne_zero.mpr hx
  rw [transform,smul_apply,smul_eq_mul,contour_column ht hn,jump_formula hn ht]
  simp only [sub_pos]
  by_cases hh : H < x
  · rw [if_pos hh,if_pos hh,Complex.ofReal_exp,← mul_assoc,
      mul_left_comm _ (2*Complex.I),← Complex.exp_add,
      ← Complex.ofReal_add,show -H*t + -t*(x-H) = -t*x by ring]
    push_cast
    linear_combination -4 * (π:ℂ) * t * Complex.exp (-(t:ℂ)*x) * Complex.I_sq
  · simp [hh]

theorem spectral_identity (ht : 0 < t) {K : Body} (h : ∀ j, eigen K j ≠ H) :
    transform ht H (resolvent K H) = Complex.ofReal (above K t H) := by
  rw [resolvent,(transform ht H).map_tsum (summable_columns K H),above,
    ← tsum_mul_left,Complex.ofReal_tsum]
  exact tsum_congr fun j => spectral_atom ht (h j)

end Polygon.Tail
