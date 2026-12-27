import Polygon.OrbitSpatialForcingMode

/-! # Exact time-filter inversion for the compact spectral seed -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
open scoped InnerProductSpace SchwartzMap
variable {C : Cutoff} {h : ℝ}

lemma band_inversion (hr : 0 < r) (hc : Away C) (g : 𝓢(Plane,ℂ)) (hh : 0 < h)
    (x ξ y : Plane) :
    let d := seed hr g hh x ξ
    (∫ τ, signal hc τ * (d.field (2*π*h*τ) y + d.field (-(2*π*h*τ)) y)) =
      (bandSeed hr hc g hh x ξ).field 0 y := by
  intro d
  let A (τ : ℝ) (ζ : Plane) := Hexagon.Packet.phase (Data.angular τ y ζ) * d.F ζ
  let F (τ : ℝ) (ζ : Plane) := signal hc τ * (A (2*π*h*τ) ζ + A (-(2*π*h*τ)) ζ)
  have hA (s : ℝ) : Integrable (A s) := d.mode_int _ (by unfold Data.angular; fun_prop)
  have he (τ : ℝ) :
      signal hc τ * (d.field (2*π*h*τ) y + d.field (-(2*π*h*τ)) y) = ∫ ζ, F τ ζ := by
    unfold F
    rw [integral_const_mul,integral_add (hA _) (hA _)]
    rfl
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have ha : Continuous (Function.uncurry F) := by
      have hd := d.cont
      have hs := (signal hc).continuous
      unfold Function.uncurry F A Data.angular Hexagon.Packet.phase
      fun_prop
    have hd := d.cont.integrable_of_hasCompactSupport d.compact (μ:=volume)
    refine ((signal hc).integrable.norm.mul_prod (hd.norm.add hd.norm)).mono'
      ha.aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Function.uncurry,F,Pi.add_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq
      (by simp [A,norm_phase])) (norm_nonneg _)
  simp_rw [he]
  rw [integral_integral_swap hF,Data.field]
  apply integral_congr_ae
  filter_upwards with ζ
  rw [bandSeed_F]
  exact mode_inversion hc hh y ζ _

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
