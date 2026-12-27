import Polygon.OrbitBandContinuous
import Polygon.OrbitBandBlock

/-! # Smoothness of factors outside a moving block -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Filter Topology Real Set OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms

variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    (O : Order n r (Fin m)) (c : Fin m → Bool) {p : Fin m → ℝ}

omit [NeZero n] in
theorem Test.continuous_slide {e : Fin m × Fin m} (h : O.Test c p e)
    (h₅ : 5 ≤ n) (T : Finset (Fin m)) :
    ContinuousAt (fun t => O.factor c (slide n p T t) e) 0 := by
  by_cases he : O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2
  · have ha (j : Fin m) : AnalyticOnNhd ℝ (fun t => slide n p T t j) univ :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
    have hx (j : Fin m) := argument_analytic (ha j) n (c j)
      (mirrorFlag (O.symm j)) (O.rev j)
    have h0 := h he
    have hs : SafeJoint n (step n*O.y c (slide n p T 0) e.1)
        (step n*O.x c (slide n p T 0) e.2) := by simpa using h0
    simp only [factor,if_pos he]
    exact ((ClearAt.diffraction_weight h₅ (hx e.1).2 (hx e.2).1 hs).neg).continuous ()
  · simp only [factor,if_neg he]
    exact continuousAt_const

omit [NeZero r] in
theorem slide_covector (F : Fin m → Label n A) (h : SmoothAngles p)
    (T : Finset (Fin m)) (x : space n) :
    ContinuousAt (fun t => O.covector F (slide n p T t) x) 0 := by
  simp only [covector_apply]
  apply tendsto_finsetSum
  intro j _
  have hc : ContinuousAt (fun t => slide n p T t j) 0 := by unfold slide; fun_prop
  have hs : sin (slide n p T 0 j) ≠ 0 := by simpa using h j
  have hd : ContinuousAt (fun y => (F j).form y (action n (O.symm j)⁻¹ x))
      ((fun t => slide n p T t j) 0) :=
    ((F j).clear_form hs).continuous (action n (O.symm j)⁻¹ x)
  exact hd.tendsto.comp hc.tendsto

end Polygon.Transfer.Shear.Order

