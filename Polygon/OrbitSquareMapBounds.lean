import Polygon.OrbitSquareMapDistortion

/-! # Two-sided bounds on the graph of the weak chain rule -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Set MeasureTheory Tail.Physical
open scoped RealInnerProductSpace
variable {R K : Body}

lemma energy_integral (f g : H K) :
    ⟪f,g⟫ = ∫ p in K.pts, ⟪f.val.val p,g.val.val p⟫ := by
  change ⟪f.val.val,g.val.val⟫ = _
  rw [L2.inner_def,← integral_indicator K.compact.measurableSet]
  apply integral_congr_ae
  have hz : Capacity.Dirichlet.realize K f.val ∈ Strict.H0 K := f.property
  filter_upwards [Strict.vanish_grad hz] with p hp
  by_cases h : p ∈ K.pts
  · rw [indicator_of_mem h]
  · have he : f.val.val p = 0 := hp (fun hx => h (interior_subset hx))
    rw [indicator_of_notMem h,he,inner_zero_left]

lemma mass_integral (f g : H K) :
    ⟪embed K f,embed K g⟫ = ∫ p in K.pts, embed K f p * embed K g p := by
  rw [L2.inner_def,← integral_indicator K.compact.measurableSet]
  apply integral_congr_ae
  have hz : Capacity.Dirichlet.realize K f.val ∈ Strict.H0 K := f.property
  filter_upwards [Strict.vanish hz] with p hp
  by_cases h : p ∈ K.pts
  · rw [indicator_of_mem h]
    rw [Real.inner_apply,mul_comm]
  · have he : embed K f p = 0 := hp (fun hx => h (interior_subset hx))
    rw [indicator_of_notMem h,he,inner_zero_left]

lemma grad_norm (u : H K) :
    ‖u‖^2 = ∫ p in K.pts, ‖u.val.val p‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using energy_integral u u

lemma grad_int (u : H K) : Integrable (fun p => ‖u.val.val p‖^2) volume := by
  simpa only [real_inner_self_eq_norm_sq] using
    L2.integrable_inner (𝕜:=ℝ) u.val.val u.val.val

set_option maxHeartbeats 1000000 in
theorem comparison (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), ∀ f : H (body hn hR x) × H R,
      WeakChain x (body hn hR x) R f →
        ‖f.2‖ ≤ 2*‖f.1‖ ∧ ‖f.1‖ ≤ 2*‖f.2‖ := by
  filter_upwards [distortion R,density_positive,map_images hn hR,substitution hn hR]
    with x hd hp hi hs f hf
  let F := fun p => ‖f.1.val.val p‖^2
  have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure Plane) R.compact.measurableSet
    (fun p _ => (mapSquare_deriv x p).hasFDerivWithinAt (s:=R.pts)) hi.1.injOn F).mp
    (grad_int f.1).integrableOn
  let J := fun p => density x p * ‖f.1.val.val (mapSquare x p)‖^2
  have hJ : Integrable J (volume.restrict R.pts) := by
    apply Integrable.congr hi'
    filter_upwards [ae_restrict_mem R.compact.measurableSet] with p hpr
    simp only [J,F,jacobian,abs_of_pos (hp p (reference_subset hR hpr)),smul_eq_mul]
  let G := fun p => ‖f.2.val.val p‖^2
  have hG : Integrable G (volume.restrict R.pts) := (grad_int f.2).integrableOn
  have he : ∀ᵐ p ∂volume.restrict R.pts, G p ≤ 4 * J p ∧ J p ≤ 4 * G p := by
    filter_upwards [hf,ae_restrict_mem R.compact.measurableSet] with p h hpr
    have hz : G p = measured (column₁ x p) (column₂ x p) (f.1.val.val (mapSquare x p)) := by
      unfold G
      rw [← measured_frame,measured,h.2,h.2]
      rfl
    rw [hz]
    exact hd p hpr _
  have h₀ := integral_mono_ae hG (hJ.const_mul 4) (he.mono fun _ h => h.1)
  have h₁ := integral_mono_ae hJ (hG.const_mul 4) (he.mono fun _ h => h.2)
  have hg : (∫ p in R.pts, G p) = ‖f.2‖^2 := (grad_norm f.2).symm
  have hj : (∫ p in R.pts, J p) = ‖f.1‖^2 := ((grad_norm f.1).trans (hs F)).symm
  rw [integral_const_mul,hg,hj] at h₀ h₁
  constructor <;> nlinarith [norm_nonneg f.1,norm_nonneg f.2]

end OrbitFactor.Quad.Physical
end Polygon
