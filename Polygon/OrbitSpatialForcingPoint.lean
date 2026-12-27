import Polygon.OrbitSpatialForcingFubini
import Polygon.OrbitSpatialForcingInversion
import Polygon.OrbitSpatialForcingQuadrature

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
open scoped SchwartzMap
variable {C : Cutoff} {h b α : ℝ}

lemma tube_unit (hr : 0 < r) (x ξ y : Plane) (s : ℝ) :
    ‖(tube x ξ r hr).a s y‖ ≤ 1 := by
  change ‖(↑(unitTaper (scaledPoint x ξ r s y)) : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_of_nonneg unitTaper.nonneg]
  exact unitTaper.le_one

set_option maxHeartbeats 500000 in
lemma planar_ae (hc : Away C) (r h : ℝ) (w : Windowed) (d : Data)
    (hw : ∀ s y, ‖w.a s y‖ ≤ 1) :
    ⇑(planarFilter hc h r (w.position d)) =ᵐ[volume] fun y =>
      ∫ τ in near h r, signal hc τ * (w.pos d (2*π*h*τ) y + w.pos d (-(2*π*h*τ)) y) := by
  have ha (s : ℝ) : ContinuousAt (w.position d) s :=
    (w.derivatives d (w.position_ae d) (w.velocity_ae d) (w.acceleration_ae d) s).1.continuousAt
  let L := ∫ ζ, ‖d.F ζ‖
  refine ambient_integral (planar_integrable hc h (fun s _ => ha s)) ?_
    ((signal hc).integrable.norm.integrableOn.mul_const (L+L)) ?_ ?_
  · have hx : Continuous (Function.uncurry (w.pos d)) := w.ha.mul d.joint
    have hs (a : ℝ → ℝ) (h : Continuous a) :
        Continuous (fun p : ℝ × Plane => w.pos d (a p.1) p.2) :=
      by simpa only [Function.comp_def,Function.uncurry] using hx.comp (show Continuous (fun p : ℝ × Plane => (a p.1,p.2)) by fun_prop)
    simpa only [Function.comp_def,Function.uncurry] using! ((signal hc).continuous.comp (show Continuous (fun p : ℝ × Plane => p.1) by fun_prop)).mul
      ((hs (fun τ => 2*π*h*τ) (by fun_prop)).add (hs (fun τ => -(2*π*h*τ)) (by fun_prop)))
  · intro τ
    let t := 2*π*h*τ
    filter_upwards [Lp.coeFn_smul (signal hc τ) (w.position d t + w.position d (-t)),
      Lp.coeFn_add (w.position d t) (w.position d (-t)),w.position_ae d t,
      w.position_ae d (-t)] with y hs he h₁ h₂
    dsimp only [t] at *
    rw [hs,Pi.smul_apply,he,Pi.add_apply,h₁,h₂,smul_eq_mul]
  intro τ y
  have hp (s : ℝ) : ‖w.pos d s y‖ ≤ L := by
    rw [Windowed.pos,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw s y)).trans (d.field_bound s y)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hp _) (hp _))) (norm_nonneg _)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
