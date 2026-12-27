import Polygon.OrbitHexWaveSommerfeldPiChain
import Polygon.OrbitHexWaveSommerfeldPiSlab
import Polygon.OrbitSpatialPrune

/-! Explicit finite-dimensional integrals for every word of a moving
polygon. The real frequency variables may be integrated in either
order relative to the spatial variables. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t ρ : ℝ}

def Layout.density (A : Layout N) (K : Body) (p : space N)
    (W : Slab) (C : Cutoff) (h t : ℝ) (i : Fin A.count) : FrequencyKernel :=
  Region.slabDensity K W C h t (Tail.Fan.delta p (A.edge i)) (centerFrame p (A.edge i)) (A.m i)

theorem Layout.Valid.absolute (H : A.Valid K (displaced p) ρ) (S : A.Smooth)
    (G : Tail.Fan.NormalData K p) (W : Slab) (C : Cutoff) (h t : ℝ) (i : Fin A.count) :
    Absolute (A.density K p W C h t i) :=
  Region.slabDensity_absolute K W C h t (G.gap _) (center_preserving p _).measurable
    (H.1 i) (S.smooth i).continuous.measurable

theorem Layout.average (A : Layout N) (K : Body) (p : space N)
    (W : Slab) (C : Cutoff) (h t : ℝ) (i : Fin A.count) :
    averageKernel (A.density K p W C h t i) = A.kernel K p W C h t i :=
  Region.slabDensity_average _ _ _ _ _ _ _ _

namespace Mesh
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P)

def density (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word) :=
  let K := domain hn hR x h s
  let f := fun E => Y.A.density K (h • s • x) Y.W E h P.t
  frequencyProduct (atBand (f D) (f C) w)

theorem pi_integral (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w : Y.Word,
      Integrable (Function.uncurry (Y.density C D x h s w)) (volume.prod volume) ∧
      Y.integral C D x h s w = (∫ X, ∫ Q, Y.density C D x h s w X Q) ∧
      Y.integral C D x h s w = (∫ Q, ∫ X, Y.density C D x h s w X Q) := by
  filter_upwards [Cone.along_arc x Y.fine.valid,Cone.along_arc x (normal_data hn hR)]
    with h hv ho s hs w
  have he := (hv s hs).absolute Y.fine.smooth (ho s hs) Y.W D h P.t
  have he' := (hv s hs).absolute Y.fine.smooth (ho s hs) Y.W C h P.t
  have hx := loop_pi he he' w
  have hp := loop_pi_swap he he' w
  simp only [Layout.average] at hx hp
  exact ⟨frequencyProduct_integrable (atBand_absolute he he' w),hx,hp⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
