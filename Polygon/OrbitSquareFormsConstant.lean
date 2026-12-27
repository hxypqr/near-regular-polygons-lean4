import Polygon.OrbitSquareFormsLinear

/-! The constant coefficient pencil in the same rotated coordinates. -/
noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical OrbitFactor.Quad.Physical
open scoped RealInnerProductSpace
variable {R : Body}

theorem square_energy_eq (F G : H R) :
    ⟪F,G⟫ = ∫ p in R.pts, dx F p * dx G p + dy F p * dy G p := by
  have hz : (embed R F,F.val.val) ∈ Strict.H0 R := F.property
  change ⟪F.val.val,G.val.val⟫ = _
  rw [L2.inner_def,← integral_indicator R.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards [Strict.vanish_grad hz] with p hp
  by_cases h : p ∈ R.pts
  · rw [indicator_of_mem h,← frame_gradient F p,← frame_gradient G p,frame_inner]
  have h₀ : F.val.val p = 0 := hp (fun hi => h (interior_subset hi))
  rw [indicator_of_notMem h,h₀,inner_zero_left]

theorem base_pencil_eq_integral (Λ : ℝ) (F G : H R) :
    ⟪F,G⟫ - Λ * ⟪embed R F,embed R G⟫ =
      ∫ p in R.pts, dx F p * dx G p + dy F p * dy G p - Λ * embed R F p * embed R G p := by
  have h₁ : Integrable (fun p => dx F p * dx G p + dy F p * dy G p)
      (volume.restrict R.pts) :=
    (((dx_L2 F).integrable_mul (dx_L2 G)).fun_add ((dy_L2 F).integrable_mul (dy_L2 G))).integrableOn
  have h₂ : Integrable (fun p => Λ * (embed R F p * embed R G p)) (volume.restrict R.pts) :=
    Integrable.const_mul (((Lp.memLp (embed R F)).integrable_mul
      (Lp.memLp (embed R G))).integrableOn) _
  rw [square_energy_eq,square_mass,← integral_const_mul,← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards with p
  ring

end Polygon.Square.Domain
