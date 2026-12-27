import Polygon.OrbitSquareSineMode

/-! Isometric exchange of the two side coordinates. -/
noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Real Tangential

variable {R : Body}

def exchange : Plane ≃ᵐ Plane :=
  (coords.trans MeasurableEquiv.prodComm).trans coords.symm

lemma coords_exchange (p : Plane) : coords (exchange p) = (Y p,X p) :=
  coords.apply_symm_apply (Y p,X p)

lemma X_exchange (p : Plane) : X (exchange p) = Y p :=
  congrArg Prod.fst (coords_exchange p)

lemma Y_exchange (p : Plane) : Y (exchange p) = X p :=
  congrArg Prod.snd (coords_exchange p)

lemma exchange_apply (p : Plane) :
    exchange p = p - (2 * p 0) • (EuclideanSpace.single 0 1 : Plane) := by
  apply coords.injective
  rw [coords_exchange, coords_apply]
  simp [X,Y,face,CornerRate.tangent,cos_add_pi_div_two,sin_add_pi_div_two,
    cos_pi_div_four,sin_pi_div_four]
  constructor <;> ring

lemma exchange_continuous : Continuous exchange := by
  rw [show ⇑exchange = fun p => p - (2 * p 0) •
    (EuclideanSpace.single 0 1 : Plane) from funext exchange_apply]
  fun_prop

theorem exchange_restricted (hR : Regular 4 R) :
    MeasurePreserving exchange (volume.restrict R.pts) (volume.restrict R.pts) := by
  have hs : MeasurePreserving Prod.swap (volume.restrict Sine.box) (volume.restrict Sine.box) := by
    change MeasurePreserving Prod.swap ((volume.prod volume).restrict
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) ((volume.prod volume).restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    rw [← Measure.prod_restrict]
    exact Measure.measurePreserving_swap
  exact (coords_restricted hR).symm.comp (hs.comp (coords_restricted hR))

lemma wave_exchange (m n : ℕ) (p : Plane) : wave m n (exchange p) = wave n m p := by
  rw [wave,wave,X_exchange,Y_exchange]
  ring

theorem exchange_wave (hR : Regular 4 R) (f : Plane → ℝ) (m n : ℕ) :
    (∫ p in R.pts, f (exchange p) * wave m n p) = ∫ p in R.pts, f p * wave n m p := by
  have h := (exchange_restricted hR).integral_comp' (fun p => f p * wave n m p)
  simp_rw [wave_exchange] at h
  exact h

end Polygon.Square.Domain
