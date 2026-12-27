import Polygon.OrbitInnerVary
import Polygon.OrbitBandContinuous

/-! # At fixed reciprocal parameters only the sine poles remain -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Filter Topology Set Module OrbitMark OrbitMark.Closing
variable {n m r : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}

theorem Label.vary_continuous (D : Label n A) {t : ℝ} (ht : sin t ≠ 0)
    (y : ℝ) (x : space n) : ContinuousAt (fun s => D.vary s y x) t := by
  by_cases hc : D.chord = true
  · simp only [vary,if_pos hc]
    exact (D.clear_form ht).continuous x
  obtain ⟨d,hd⟩ := D.polynomial x
  obtain ⟨p,hp⟩ := hd.line (0,y⁻¹) (1,0)
  have he (s) : D.numerator (s,y⁻¹) x = p.eval s := by simpa using (hp s).symm
  simp only [vary,if_neg hc,LinearMap.smul_apply,smul_eq_mul,he]
  apply ContinuousAt.mul
  · fun_prop
  · apply p.continuous.continuousAt.comp
    unfold Label.outerAt
    simp only [cot_eq_cos_div_sin]
    fun_prop (disch := assumption)

omit [NeZero r] in
theorem Order.varied_continuous (O : Order n r (Fin m)) (F : Fin m → Label n A)
    (y : Fin m → ℝ) (q : ℝ → Fin m → ℝ) (hq : ∀ j, ContinuousAt (fun t => q t j) 0)
    (hs : Order.SmoothAngles (q 0)) (x : space n) :
    ContinuousAt (fun t => O.varied F (q t) y x) 0 := by
  simp only [varied,LinearMap.sum_apply,LinearMap.comp_apply]
  apply tendsto_finsetSum
  intro j _
  exact ((F j).vary_continuous (hs j) (y j) (action n (O.symm j)⁻¹ x)).tendsto.comp
    (hq j).tendsto

end Polygon.Transfer.Shear
