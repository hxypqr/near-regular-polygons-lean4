import Polygon.OrbitSpatialExactClassical
import Polygon.OrbitSpatialExactChart

/-! # Physical truncated sheets reduced to an integral on the stationary set -/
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

def pulledField (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (V : Y.SeriesBundle Z S w J) (l : Fin (S.degree+1) → Beam.Image)
    (C D : Cutoff) (x : space N) (k : ℕ) (h s : ℝ) :=
  Y.classicalDensity Z S w X J V l C D (domain hn hR x h s) k (h • s • x) h

theorem sheet_stationary (hc : Jᶜ.card = m) (hh : 0 < h)
    (T : Longitudinal.Chart S.degree (CycleSpace S.degree))
    (hf : T.Covers (Y.pulledField Z S w X J V l C D x k h s))
    (ha : Integrable (T.reduced (Y.pulledField Z S w X J V l C D x k h s) h))
    (hj : Jet B E (marginal (T.reduced (Y.pulledField Z S w X J V l C D x k h s) h))) :
    let f := Y.pulledField Z S w X J V l C D x k h s
    ‖Y.truncatedValue Z S w X J V l C D x k h s -
      (Longitudinal.base S.degree * h^((m:ℝ)/2-1)) •
        (phase (((S.degree:ℝ)+1)*π/4) * ∫ r, T.density f (axis S.degree r))‖ ≤
      Longitudinal.base S.degree * jetConstant S.degree B E * h^((m:ℝ)/2) := by
  intro f
  have hm : J.card + m = S.degree + 1 := by
    rw [← hc,Finset.card_add_card_compl,Fintype.card_fin]
  have he : Y.truncatedValue Z S w X J V l C D x k h s = Longitudinal.measured J.card (T.reduced f h) h := by
    rw [Y.truncated_integral Z S w X J V l C D x k hh]
    change slotScale S J h * (∫ v, f v) = _
    rw [T.change f hf h,slotScale,Longitudinal.measured,Longitudinal.normalized,inv_pow]
    ring
  rw [he]
  simpa only [mainTerm,Longitudinal.Chart.axis_reduced] using scaled_jet hm ha hj hh

end Mesh
end Polygon.Transfer.NormalForm.Sectors
