import Polygon.OrbitSpatialForcingFilter

/-! # Passing a Bochner time integral in ambient mass to classical representatives -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open scoped InnerProductSpace

lemma ambient_integral {μ : Measure ℝ} [SigmaFinite μ] {G : ℝ → Ambient}
    {F : ℝ → Plane → ℂ} {b : ℝ → ℝ} (hg : Integrable G μ)
    (hc : Continuous (Function.uncurry F)) (hb : Integrable b μ)
    (he : ∀ t, ⇑(G t) =ᵐ[volume] F t) (hf : ∀ t p, ‖F t p‖ ≤ b t) :
    ⇑(∫ t, G t ∂μ) =ᵐ[volume] fun y => ∫ t, F t y ∂μ := by
  have hi (S : Set Plane) (hs : volume S < ⊤) :
      Integrable (Function.uncurry F) (μ.prod (volume.restrict S)) := by
    have h₁ : Integrable (fun _ : Plane => (1:ℝ)) (volume.restrict S) :=
      integrableOn_const hs.ne
    exact (hb.mul_prod h₁).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun z => (hf z.1 z.2).trans_eq (mul_one _).symm)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun S _ hs => integrableOn_Lp_of_measure_ne_top _ (by norm_num) hs.ne
  · exact fun S _ hs => (hi S hs).integral_prod_right
  intro S hS hs
  rw [← L2.inner_indicatorConstLp_one hS hs.ne,← integral_inner hg,
    ← integral_integral_swap (hi S hs)]
  apply integral_congr_ae
  filter_upwards with t
  rw [L2.inner_indicatorConstLp_one]
  exact setIntegral_congr_ae hS ((he t).mono fun _ e _ => e)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
