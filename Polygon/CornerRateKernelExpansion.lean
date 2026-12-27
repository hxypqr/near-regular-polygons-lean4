import Polygon.TailPhysicalSpace
import Polygon.SpectralGrowth

/-! The actual Dirichlet modes are normalized in the energy space.
Rescale to unit mass, then integrate their heat expansion. No
assumption on convergence or exchange of sum and integral is needed. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace

def term (K : Body) (t : ℝ) (j : ℕ) (x : Plane) :=
  exp (-t*eigen K j) * (e K j x)^2

lemma normalized (K : Body) (j : ℕ) :
    (∫ x, (e K j x)^2 ∂volume) = 1 := by
  have h := L2.inner_def (𝕜 := ℝ) (e K j) (e K j)
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,
    (on_mass K).norm_eq_one j,one_pow] at h
  exact h.symm

lemma integrable (K : Body) (t : ℝ) (j : ℕ) :
    Integrable (term K t j) volume := by
  have hi : Integrable (fun x => ‖e K j x‖^2) volume :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (e K j)) (by simp)
  simp only [Real.norm_eq_abs,sq_abs] at hi
  exact hi.const_mul _

lemma term_integral (K : Body) (t : ℝ) (j : ℕ) :
    (∫ x, term K t j x ∂volume) = exp (-t*eigen K j) := by
  unfold term
  rw [integral_const_mul,normalized,mul_one]

lemma trace (K : Body) {t : ℝ} (ht : 0 < t) :
    (∫ x, ∑' j, term K t j x ∂volume) = heat K t := by
  have hn (j : ℕ) (x : Plane) : ‖term K t j x‖ = term K t j x := by
    exact Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have hs : Summable (fun j => ∫ x, ‖term K t j x‖ ∂volume) := by
    simp_rw [hn,term_integral]
    exact heat_summable K ht
  rw [← integral_tsum_of_summable_integral_norm (integrable K t) hs]
  simp_rw [term_integral,heat]

end Polygon.CornerRate.Kernel
