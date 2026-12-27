import Polygon.OrbitHexWaveSommerfeldSlotLeg

/-! In each term the variable at a chosen site appears only in its
mask and its two adjacent bare kernels. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}

namespace Mesh
variable (Y : Mesh P) (Z : Slab) (C D : Cutoff) (x : space N)

def slotOuter (h s : ℝ) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ) :=
  Y.outerMasks S w i X (domain hn hR x h s) * slotFrequency S C D Q *
    ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) * Y.remnant Z (h • s • x) h S w i X Q

lemma slot_split (h s : ℝ) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ) (y : Plane) :
    Y.slotField Z C D x h s S w (splice i X y,Q) =
      Y.slotOuter Z C D x h s S w i X Q *
      (interior (domain hn hR x h s).pts).indicator (Y.slotPair Z (h • s • x) h S w i X Q) y := by
  rw [slot_formula]
  dsimp only
  rw [split_masks,split_legs,slotOuter]
  by_cases hy : y ∈ interior (domain hn hR x h s).pts
  · rw [indicator_of_mem hy,indicator_of_mem hy,slotPair]
    ring
  rw [indicator_of_notMem hy,indicator_of_notMem hy]
  simp

theorem slot_slice :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ S : Window.Schedule (P.n+1),
      ∀ (w : Y.SlotWord S) (i : Fin (S.degree+1)),
      Y.slotIntegral Z C D x h s S w =
        ∫ Q : Fin (S.degree+1) → ℝ, ∫ X : Fin S.degree → Plane,
          Y.slotOuter Z C D x h s S w i X Q *
          ∫ y in interior (domain hn hR x h s).pts, Y.slotPair Z (h • s • x) h S w i X Q y := by
  filter_upwards [Y.slot_field Z C D x] with h he s hs S w i
  obtain ⟨hi,hj⟩ := he s hs S w
  rw [hj,integral_splice i hi]
  simp_rw [slot_split,integral_const_mul,integral_indicator isOpen_interior.measurableSet]

end Mesh
end Polygon.Transfer.NormalForm.Sectors

