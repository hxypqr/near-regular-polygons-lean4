import Polygon.OrbitSpatialExactAtlas

/-! # The physical stationary sum with a common finite jet estimate -/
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

abbrev SheetAtlas {n : ℕ} (S : Window.Schedule n) :=
  Longitudinal.Atlas S.degree (Fin (S.degree+1) → Beam.Image) (CycleSpace S.degree)

variable {V : Y.SeriesBundle Z S w J} {m k : ℕ} {B E : ℝ}

def axisWeight (m : ℕ) (T : SheetAtlas S)
    (F : Finset (Fin (S.degree+1) → Beam.Image)) (h : ℝ) :=
  (Longitudinal.base S.degree * h^((m:ℝ)/2-1)) •
    (phase (((S.degree:ℝ)+1)*π/4) * T.axisIntegral F)

theorem family_stationary (hc : Jᶜ.card = m) (hh : 0 < h)
    (T : SheetAtlas S) {F : Finset (Fin (S.degree+1) → Beam.Image)}
    (hf : T.Valid F (fun l => Y.pulledField Z S w X J V l C D x k h s))
    (hj : Jet B E (marginal (T.reduced F h))) :
    ‖(∑ l ∈ F, Y.truncatedValue Z S w X J V l C D x k h s) - axisWeight m T F h‖ ≤
      Longitudinal.base S.degree * jetConstant S.degree B E * h^((m:ℝ)/2) := by
  have hm : J.card + m = S.degree + 1 := by
    rw [← hc,Finset.card_add_card_compl,Fintype.card_fin]
  have he : (∑ l ∈ F, Y.truncatedValue Z S w X J V l C D x k h s) =
      Longitudinal.measured J.card (T.reduced F h) h := by
    simp_rw [fun l => Y.truncated_integral Z S w X J V l C D x k hh s]
    rw [← Finset.mul_sum]
    change slotScale S J h * (∑ l ∈ F, ∫ v, Y.pulledField Z S w X J V l C D x k h s v) = _
    rw [hf.change h,slotScale,Longitudinal.measured,Longitudinal.normalized,inv_pow]
    ring
  rw [he]
  simpa only [mainTerm,axisWeight,Atlas.reduced_axis,Atlas.axisIntegral]
    using scaled_jet hm (hf.integrable h) hj hh

theorem family_rate (hc : Jᶜ.card = m)
    (T : ℝ → ℝ → SheetAtlas S) {F : Finset (Fin (S.degree+1) → Beam.Image)}
    (H : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      (T h s).Valid F (fun l => Y.pulledField Z S w X J V l C D x k h s) ∧
      Jet B E (marginal ((T h s).reduced F h))) :
    Rate ((m:ℝ)/2) (fun h s => (∑ l ∈ F, Y.truncatedValue Z S w X J V l C D x k h s) -
      axisWeight m (T h s) F h) := by
  refine ⟨Longitudinal.base S.degree * jetConstant S.degree B E,?_⟩
  filter_upwards [H,self_mem_nhdsWithin] with h he (hh : 0 < h) s hs
  exact family_stationary hc hh (T h s) (he s hs).1 (he s hs).2

end Mesh
end Polygon.Transfer.NormalForm.Sectors
