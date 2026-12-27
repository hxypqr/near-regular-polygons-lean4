import Polygon.OrbitHexWaveSommerfeldPiConfiguration
import Polygon.OrbitSpatialSparse

/-! Joint scalar densities of the retained words, indexed by endpoint masks. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N]

lemma shiftSites_preserving :
    MeasurePreserving (shiftSites (n:=n)) volume volume := by
  let e := Equiv.addRight (1 : Fin (n+1))
  have he : shiftSites = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => Plane) e) := by
    funext X i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change X (previous (j+1)) = X j
    rw [previous_next]
  rw [he]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => Plane) e

namespace Mesh
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P)

def packet (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word) :=
  Y.A.configuration (domain hn hR x h s) (h • s • x) C D P.t w

def integrand (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word) :=
  (Y.packet C D x h s w).density (fun _ => Y.W) h

theorem packet_eq (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word)
    (z : CycleSpace P.n) :
    Y.integrand C D x h s w z = Y.orderedDensity C D x h s w z.1 z.2 :=
  Layout.configuration_eq _ _ _ _ _ _ _ _ _ _

theorem joint (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w : Y.Word,
      Integrable (Y.integrand C D x h s w) ∧
      Y.integral C D x h s w = ∫ z, Y.integrand C D x h s w z := by
  filter_upwards [Y.pi_integral C D x,Y.ordered_integral C D x] with h hi he s hs w
  have hm := (shiftSites_preserving (n:=P.n)).prod
    (MeasurePreserving.id (volume : Measure (Fin (P.n+1) → ℝ)))
  have ht : Integrable (Y.integrand C D x h s w) := by
    refine (hm.integrable_comp_of_integrable (hi s hs w).1).congr ?_
    exact Eventually.of_forall (fun z => (Y.packet_eq _ _ _ _ _ _ z).symm)
  refine ⟨ht,(he s hs w).1.trans ?_⟩
  refine Eq.trans ?_ (integral_prod _ ht).symm
  simp only [packet_eq]

variable {k d : ℕ}

def grouped (C D : Cutoff) (x : space N) (c : Y.Classify k d)
    (i : Fin k ⊕ Fin d) (h s : ℝ) (z : CycleSpace P.n) :=
  ∑ w ∈ Y.retained with c w = i, Y.integrand C D x h s w z

theorem localized_joint (C D : Cutoff) (x : space N) (c : Y.Classify k d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ i,
      Integrable (Y.grouped C D x c i h s) ∧
      Y.localized C D x c i h s = ∫ z, Y.grouped C D x c i h s z := by
  filter_upwards [Y.joint C D x] with h he s hs i
  refine ⟨integrable_finsetSum _ (fun w _ => (he s hs w).1),?_⟩
  unfold grouped localized
  rw [integral_finsetSum _ (fun w _ => (he s hs w).1)]
  exact Finset.sum_congr rfl (fun w _ => (he s hs w).2)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
