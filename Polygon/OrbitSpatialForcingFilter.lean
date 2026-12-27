import Polygon.OrbitSpatialForcingAnchor

/-! # The planar time integral used for the two initial Cauchy data -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
variable {C : Cutoff} {h : ℝ}

def planarFilter (hc : Away C) (h T : ℝ) (u : ℝ → Ambient) : Ambient :=
  ∫ τ in near h T, signal hc τ • (u (2*π*h*τ) + u (-(2*π*h*τ)))

lemma planar_integrable (hc : Away C) (h : ℝ)
    (hu : ∀ t : ℝ, |t| ≤ T → ContinuousAt u t) :
    IntegrableOn (fun τ => signal hc τ • (u (2*π*h*τ) + u (-(2*π*h*τ)))) (near h T) := by
  have hcont : ContinuousOn u (Icc (-T) T) := fun t ht =>
    (hu t (abs_le.mpr ht)).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  apply ((signal hc).integrable.norm.integrableOn.mul_const (B+B)).mono'
  · apply ContinuousOn.aestronglyMeasurable _ (near_measurable h T)
    intro τ hτ
    change |2*π*h*τ| < T at hτ
    have hd : ContinuousAt (fun b => 2*π*h*b) τ := by fun_prop
    exact ((signal hc).continuous.continuousAt.smul
      (((hu _ hτ.le).comp hd).add (((hu _ (abs_neg _ |>.le.trans hτ.le)).comp continuous_neg.continuousAt).comp hd))).continuousWithinAt
  filter_upwards [ae_restrict_mem (near_measurable h T)] with τ hτ
  change |2*π*h*τ| < T at hτ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hB _ (abs_le.mp hτ.le)) (hB _ (abs_le.mp ((abs_neg _).le.trans hτ.le)))))
    (norm_nonneg _)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
