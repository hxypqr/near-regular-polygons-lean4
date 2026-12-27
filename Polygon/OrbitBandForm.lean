import Polygon.OrbitBandClear
import Polygon.OrbitShearVariation

/-! # Meromorphic dependence of deformed lengths on the shear angle

The polynomial degree can depend on the input deformation. Clearing
denominators for finitely many basis vectors suffices for the whole dual.
-/
noncomputable section
namespace Polygon.Transfer
open Real Set Module OrbitMark OrbitMark.Closing
variable {u : ℝ}

theorem ClearAt.polynomial {g : ℝ → ℝ} (h : ClearAt u (fun t (_ : Unit) => g t))
    (p : Polynomial ℝ) : ClearAt u (fun t (_ : Unit) => p.eval (g t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial i c =>
    simp only [Polynomial.eval_monomial]
    exact (const (fun _ => c)).mul (h.pow i)

theorem ClearAt.dual {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : ℝ → Dual ℝ V) (h : ∀ x, ClearAt u (fun t (_ : Unit) => L t x)) :
    ClearAt u (fun t x => L t x) := by
  let b := Module.finBasis ℝ V
  have he : (fun t x => L t x) = fun t x => ∑ i, b.coord i x * L t (b i) := by
    funext t x
    have hx : ∑ i, b.coord i x • b i = x := b.sum_repr x
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (L t) hx.symm
  rw [he]
  exact sum Finset.univ (f := fun i t x => b.coord i x * L t (b i)) fun i _ =>
    (const (b.coord i)).mul ((h (b i)).comp fun _ => ())

theorem ClearAt.cotangent (hs : sin u ≠ 0) :
    ClearAt u (fun t (_ : Unit) => cot t) := by
  have h : AnalyticOnNhd ℝ sin univ := fun t _ => Real.analyticAt_sin
  have g : ClearAt u (fun t (_ : Unit) => cos t) :=
    analytic fun _ t _ => Real.analyticAt_cos
  simp only [cot_eq_cos_div_sin,div_eq_mul_inv]
  exact g.mul (inv h hs)

namespace Shear.Label
variable {n : ℕ} [NeZero n] {A : Piece n → Prop} (D : Label n A)

theorem clear_exponent (hs : sin u ≠ 0) :
    ClearAt u (fun t (_ : Unit) => D.exponent t) := by
  unfold exponent
  simp only [div_eq_mul_inv]
  exact ((ClearAt.cotangent hs).neg.sub (ClearAt.const _)).mul (ClearAt.const _)

lemma slice (x : space n) :
    ∃ p : Polynomial ℝ, ∀ t, p.eval t = D.numerator (t,D.b) x := by
  obtain ⟨d,hd⟩ := D.polynomial x
  obtain ⟨p,hp⟩ := hd.line (0,D.b) (1,0)
  exact ⟨p,fun t => by simpa using hp t⟩

theorem clear_form (hs : sin u ≠ 0) :
    ClearAt u (fun t x => D.form t x) := by
  apply ClearAt.dual
  intro x
  obtain ⟨p,hp⟩ := D.slice x
  have h : ClearAt u (fun t (_ : Unit) => sin t) :=
    ClearAt.analytic fun _ t _ => Real.analyticAt_sin
  simp only [form, LinearMap.smul_apply,smul_eq_mul,← hp,div_eq_mul_inv]
  exact (h.neg.mul (ClearAt.const _)).mul ((D.clear_exponent hs).polynomial p)

end Shear.Label
end Polygon.Transfer
