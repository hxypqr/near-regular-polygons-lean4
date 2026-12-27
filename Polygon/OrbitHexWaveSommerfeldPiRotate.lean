import Polygon.OrbitHexWaveSommerfeldPiMesh
import Polygon.OrbitSpatialCandidate

/-! Index the independent spatial variables by the masks that support
them. Step i then moves from site previous(i) to site i. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N]

lemma previous_step (i : Fin (n+1)) : previous i + 1 = i := by
  cases i using Fin.cases <;> simp [previous,Fin.coeSucc_eq_succ]

lemma previous_next (i : Fin (n+1)) : previous (i+1) = i := add_right_cancel (previous_step _)

def shiftSites (X : Fin (n+1) → Plane) (i : Fin (n+1)) : Plane := X (previous i)

lemma shiftSites_integral (f : (Fin (n+1) → Plane) → ℂ) :
    (∫ X, f (shiftSites X)) = ∫ X, f X := by
  let e := Equiv.addRight (1 : Fin (n+1))
  have he : shiftSites = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => Plane) e) := by
    funext X i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change X (previous (j+1)) = X j
    rw [previous_next]
  rw [he]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => Plane) e).integral_comp' f

namespace Mesh
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P)

def orderedDensity (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word)
    (X : Fin (P.n+1) → Plane) (Q : Fin (P.n+1) → ℝ) :=
  Y.density C D x h s w (shiftSites X) Q

theorem ordered_integral (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w : Y.Word,
      Y.integral C D x h s w = (∫ X, ∫ Q, Y.orderedDensity C D x h s w X Q) ∧
      Y.integral C D x h s w = (∫ Q, ∫ X, Y.orderedDensity C D x h s w X Q) := by
  filter_upwards [Y.pi_integral C D x] with h hi s hs w
  obtain ⟨_,he,hf⟩ := hi s hs w
  refine ⟨he.trans (shiftSites_integral (fun X => ∫ Q, Y.density C D x h s w X Q)).symm,
    hf.trans (integral_congr_ae ?_)⟩
  exact Eventually.of_forall (fun Q => (shiftSites_integral
    (fun X => Y.density C D x h s w X Q)).symm)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
