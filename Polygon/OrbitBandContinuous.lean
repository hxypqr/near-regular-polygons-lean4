import Polygon.OrbitBandOutside

/-! # Continuity of the factors left after taking residues -/
noncomputable section
namespace Polygon.Transfer
open Filter Topology Real Set OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms

theorem ClearAt.continuous {X : Type*} {f : ℝ → X → ℝ} {u : ℝ}
    (h : ClearAt u f) (x : X) : ContinuousAt (fun t => f t x) u := by
  obtain ⟨q,hq,hu,hf⟩ := h
  have hc := (hq u (mem_univ _)).continuousAt
  apply (((hf x u (mem_univ _)).continuousAt).div hc hu).congr
  filter_upwards [hc.eventually_ne hu] with t ht
  exact (mul_div_cancel_left₀ _ ht)

namespace Shear.Order
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    (O : Order n r (Fin m)) (c : Fin m → Bool) {p : Fin m → ℝ}

omit [NeZero n] in
theorem Test.continuous {e : Fin m × Fin m} (h : O.Test c p e)
    (h₅ : 5 ≤ n) (i : Fin m) :
    ContinuousAt (fun t => O.factor c (shift n p i t) e) 0 := by
  by_cases he : O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2
  · have ha (j : Fin m) : AnalyticOnNhd ℝ (fun t => shift n p i t j) univ :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
    have hx (j : Fin m) := argument_analytic (ha j) n (c j)
      (mirrorFlag (O.symm j)) (O.rev j)
    have h0 := h he
    have hs : SafeJoint n (step n*O.y c (shift n p i 0) e.1)
        (step n*O.x c (shift n p i 0) e.2) := by simpa using h0
    simp only [factor,if_pos he]
    exact ((ClearAt.diffraction_weight h₅ (hx e.1).2 (hx e.2).1 hs).neg).continuous ()
  · simp only [factor,if_neg he]
    exact continuousAt_const

omit [NeZero r] in
theorem continuous_covector (F : Fin m → Label n A) (h : SmoothAngles p)
    (i : Fin m) (x : space n) :
    ContinuousAt (fun t => O.covector F (shift n p i t) x) 0 := by
  simp only [covector_apply]
  apply tendsto_finsetSum
  intro j _
  have hc : ContinuousAt (fun t => shift n p i t j) 0 := by unfold shift; fun_prop
  have hs : sin (shift n p i 0 j) ≠ 0 := by simpa using h j
  have hd : ContinuousAt (fun y => (F j).form y (action n (O.symm j)⁻¹ x))
      ((fun t => shift n p i t j) 0) :=
    ((F j).clear_form hs).continuous (action n (O.symm j)⁻¹ x)
  exact hd.tendsto.comp hc.tendsto

end Shear.Order
end Polygon.Transfer
