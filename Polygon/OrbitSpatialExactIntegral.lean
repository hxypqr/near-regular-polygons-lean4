import Polygon.OrbitSpatialExactPhase

/-! # The oscillatory integral of one physical mixed sheet

Time normalization and the direct factors' square-root singularities are
extracted outside the integral. The remaining measure is the original
product of Lebesgue measures, with the actual moving interior indicator. -/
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

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (l : Fin (S.degree+1) → Beam.Image)

def slotPhase (u : space N) (v : CycleSpace S.degree) :=
  Beam.action (beams (Y.A.edge ∘ w) (elapsed P S) X) J u (elapsed P S) l
    (fun i => v.1 (previous i)) v.1 v.2

def slotScale (h : ℝ) :=
  ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) * (√h:ℂ)⁻¹^J.card

def symbolProduct (u : space N) (h : ℝ) (v : CycleSpace S.degree) :=
  ∏ i, Beam.fullFactor (beams (Y.A.edge ∘ w) (elapsed P S) X) J (Y.slotApertures Z S)
    u h (elapsed P S) l i (v.1 (previous i)) (v.1 i) (v.2 i)

def principalProduct (u : space N) (h : ℝ) (v : CycleSpace S.degree) :=
  ∏ i, Beam.leadingFactor (beams (Y.A.edge ∘ w) (elapsed P S) X) J (Y.slotApertures Z S)
    u h l i (v.1 (previous i)) (v.1 i) (v.2 i)

def oscillatoryDensity (C D : Cutoff) (K : Body) (u : space N) (h : ℝ)
    (v : CycleSpace S.degree) :=
  phase (Y.slotPhase S w X J l u v / h) * (Y.slotPacket C D K u S w).amplitude v *
    Y.symbolProduct Z S w X J l u h v

theorem imageField_phase (C D : Cutoff) (K : Body) (u : space N) (hh : 0 < h)
    (v : CycleSpace S.degree) :
    Y.imageField C D K h S w (Y.partialPath Z S
      (beams (Y.A.edge ∘ w) (elapsed P S) X) J u h l) v =
      slotScale S J h * Y.oscillatoryDensity Z S w X J l C D K u h v := by
  let B := beams (Y.A.edge ∘ w) (elapsed P S) X
  let amp := (Y.slotPacket C D K u S w).amplitude v
  change amp * ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) *
      (∏ i, Beam.mixed B J (Y.slotApertures Z S) u h (elapsed P S) l i
        (v.1 (previous i)) (v.1 i) (v.2 i)) = _
  rw [Beam.mixed_product_phase B J _ u hh _ l (fun i => v.1 (previous i)) v.1 v.2]
  unfold oscillatoryDensity slotScale slotPhase symbolProduct
  dsimp only [amp,B]
  ring

theorem mixedValue_phase (C D : Cutoff) (x : space N) (hh : 0 < h) (s : ℝ) :
    Y.mixedValue Z C D x S w X J l h s = slotScale S J h *
      ∫ v, Y.oscillatoryDensity Z S w X J l C D (domain hn hR x h s) (h • s • x) h v := by
  rw [mixedValue,imageIntegral,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (Y.imageField_phase Z S w X J l C D _ _ hh))

theorem integrable_oscillatory (C D : Cutoff) {K : Body} {u : space N}
    (G : Tail.Fan.NormalData K u) (hh : 0 < h) :
    Integrable (Y.oscillatoryDensity Z S w X J l C D K u h) := by
  have hf := Y.partial_integrable Z S w (beams (Y.A.edge ∘ w) (elapsed P S) X)
    J C D G h l
  have hs : slotScale S J h ≠ 0 := by
    have hp : (↑(2*π*h):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hr : (√h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hh).ne'
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp)) (pow_ne_zero _ (inv_ne_zero hr))
  apply (hf.const_mul (slotScale S J h)⁻¹).congr
  filter_upwards with v
  rw [Y.imageField_phase Z S w X J l C D _ _ hh,inv_mul_cancel_left₀ hs]

end Mesh
end Polygon.Transfer.NormalForm.Sectors
