import Polygon.OrbitSpatialExactSheet

/-! # Stationary approximation on time-dependent charts of a physical sheet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}


open Longitudinal
variable {V : Y.SeriesBundle Z S w J} {m k : ℕ} {B E : ℝ}

theorem sheet_rate (hc : Jᶜ.card = m)
    (T : ℝ → ℝ → Longitudinal.Chart S.degree (CycleSpace S.degree))
    (ha : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      let f := Y.pulledField Z S w X J V l C D x k h s
      (T h s).Covers f ∧ Integrable ((T h s).reduced f h) ∧
        Jet B E (marginal ((T h s).reduced f h))) :
    Rate ((m:ℝ)/2) (fun h s =>
      let f := Y.pulledField Z S w X J V l C D x k h s
      Y.truncatedValue Z S w X J V l C D x k h s -
        (Longitudinal.base S.degree * h^((m:ℝ)/2-1)) •
          (phase (((S.degree:ℝ)+1)*π/4) * ∫ r, (T h s).density f (axis S.degree r))) := by
  refine ⟨Longitudinal.base S.degree * jetConstant S.degree B E,?_⟩
  filter_upwards [ha,self_mem_nhdsWithin] with h he (hh : 0 < h) s hs
  exact sheet_stationary hc hh (T h s) (he s hs).1 (he s hs).2.1 (he s hs).2.2

end Mesh
end Polygon.Transfer.NormalForm.Sectors
