import Polygon.OrbitSpatialWaveOdd
import Polygon.OrbitSpatialWaveWall
import Polygon.OrbitRouteMovingFlight

/-! # Full-plane representatives for the physical chart operators -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

open OrbitMark Metric Shear Shear.Billiard
variable {n : ℕ} [NeZero n] {z : space n} {x : Plane} {l : ℝ} {i : Option (Fin n)}

def room (K : Body) : Region := ⟨K.pts,K.compact.isClosed,K.convex,K.inside⟩

def imageWave (z : space n) : Option (Fin n) → Operators Ambient
  | none => 1
  | some j => 1 - Region.pull (Path.mirrorIso z j)

lemma projected_room (K : Body) (f : Ambient) :
    (restrictWave K f).val =
      (Charts.mask (interior (room K).pts) isOpen_interior.measurableSet).multiplier f := by
  let F := Charts.mask (interior (room K).pts) isOpen_interior.measurableSet
  apply Lp.ext
  filter_upwards [projected_ae K f,F.clip_ae f] with p hp he
  change ((closed K).orthogonalProjectionOnto f).val p = F.clip f p
  rw [hp,he]
  change _ = (interior K.pts).indicator (fun _ => (1:ℂ)) p * f p
  by_cases h : p ∈ interior K.pts
  · rw [if_pos h,indicator_of_mem h,one_mul]
  rw [if_neg h,indicator_of_notMem h,zero_mul]

lemma projected_image (K : Body) (z : space n) (i : Option (Fin n)) (f : Ambient) :
    (restrictWave K (imageWave z i f)).val = fold (room K) z i f := by
  rw [projected_room]
  cases i <;> rfl

theorem disk_trace (H : Arena z K) (hi : diskChart z K x l i)
    (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : Function.support φ ⊆ ball x l)
    (hf : ⇑f =ᵐ[volume] φ) (hd : ⇑d =ᵐ[volume] lapC φ) :
    TraceLap K (imageWave z i f) (imageWave z i d) := by
  cases i with
  | none =>
    exact trace_of_smooth h hc (fun p hp => not_ne_iff.mp (fun he => hp.2 (hi (hs he)))) hf hd
  | some j =>
    exact trace_odd (Path.mirrorIso z j) h hc (odd_zero H hi hs) hf hd

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
