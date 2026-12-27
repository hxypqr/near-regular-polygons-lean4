import Polygon.OrbitSpatialWaveComplex
import Polygon.OrbitRouteMovingPhysical

/-! # Odd reflection of a compactly supported field in a moving wall disk -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

open OrbitMark Metric Shear Shear.Billiard
variable {n : ℕ} [NeZero n] {z : space n} {x : Plane} {l : ℝ} {j : Fin n}

lemma wall_fixed (H : Arena z K) (h : diskChart z K x l (some j))
    {p : Plane} (hp : p ∈ frontier K.pts) (he : reflectSide j z p ∈ ball x l) :
    reflectSide j z p = p := by
  obtain ⟨c,hc,_,hd⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hd _ he
  have ht : reflectSide j z (reflectSide j z p) = p := bounce_twice _ _ _
  rw [ht] at h₃
  have hu : face z j (reflectSide j z p) ≤ 1 := le_of_not_gt (fun a => hp.2 (h₃.mpr a))
  have hv := (H.inside p).mp (K.compact.isClosed.frontier_subset hp) j
  have hw : reflectSide j z p ∈ frontier K.pts := by
    refine ⟨subset_closure (h₁.mpr hu),fun ht' => ?_⟩
    have hl := h₂.mp ht'
    rw [H.mirror_face hc] at hl
    linarith
  exact (h₄ hw).2.symm.trans ht

lemma odd_zero (H : Arena z K) (h : diskChart z K x l (some j))
    (hs : Function.support φ ⊆ ball x l) (p : Plane) (hp : p ∈ frontier K.pts) :
    φ p = φ (Path.mirrorIso z j p) := by
  change φ p = φ (reflectSide j z p)
  by_cases hu : p ∈ ball x l
  · obtain ⟨c,hc,_,hd⟩ := h
    rw [((hd p hu).2.2.2 hp).2]
  by_cases hv : reflectSide j z p ∈ ball x l
  · rw [wall_fixed H h hp hv]
  exact (not_ne_iff.mp (fun he => hu (hs he))).trans (not_ne_iff.mp (fun he => hv (hs he))).symm

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
