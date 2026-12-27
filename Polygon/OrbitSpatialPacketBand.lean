import Polygon.OrbitSpatialInputScalar
import Polygon.OrbitSpatialOutputScalar
import Polygon.OrbitSpatialCoherentRetained
import Polygon.OrbitHexWaveSommerfeldMaskNorm
import Polygon.OrbitHexWaveSommerfeldSlotBox

/-! # Frequency support and the scalar-to-operator loss of one power -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped ContDiff
variable {i : Fin (S.degree+1)} {b a : ℝ}

def InBandPass (C D : Cutoff) (b a : ℝ) :=
  ∀ (i : TimeSlot) (p : ℝ), (i.bandpass C D).chi 3 p ≠ 0 → p ∈ Icc b a

lemma inBandPass (H : Surrounds D C) : ∃ b a : ℝ, 0 < b ∧ b ≤ a ∧ InBandPass C D b a := by
  obtain ⟨b,a,hb,ha,he⟩ := bandpass_interval H
  refine ⟨b,a,hb,ha,fun i p hp => he i p ?_⟩
  exact left_ne_zero_of_mul hp

lemma cost_power {h : ℝ} (hh : 0 < h) (B M q v : ℝ) :
    B/h * (M*h^(q+1)*v) = B*M*h^q*v := by
  rw [Real.rpow_add hh,Real.rpow_one]
  field_simp

lemma screen_real {z : space N} {e : Fin N} {B α : ℝ} {J : ℕ → ℝ}
    {u : FilterMask} (H : Shear.Billiard.Angular.Screen z e B α J u) :
    ∀ y, ∃ r : ℝ, u.f y = ↑r := by
  obtain ⟨w,_,he⟩ := H.profile
  exact fun y => ⟨_,he y⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
