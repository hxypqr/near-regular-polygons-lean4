import Polygon.OrbitRouteMovingPhysical
import Polygon.OrbitRouteMovingTravel

/-! # Passage from a developed planar packet to a physical reflected chart -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Tail Shear.Billiard
open scoped SchwartzMap

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {A : Layout n} {z : space n} {h r b : ℝ} {S : Set 𝓢(Plane,ℂ)}

lemma fold_bound (V : Region) (z : space n) (i : Option (Fin n)) (v : Ambient) :
    ‖fold V z i v‖ ≤ 2*‖v‖ := by
  let F := Charts.mask (interior V.pts) isOpen_interior.measurableSet
  cases i with
  | none => exact (F.clip_le v).trans (by linarith [norm_nonneg v])
  | some i =>
    let e := Shear.Path.mirrorIso z i
    refine (F.clip_le (v-Region.pull e v)).trans ?_
    rw [one_mul]
    exact (norm_sub_le _ _).trans (by rw [Region.norm_pull,two_mul])

lemma transfer_bound (V : Region) (z : space n) (i : Option (Fin n))
    (e : Plane ≃ᵢ Plane) (F : FilterMask) (u v : Ambient) :
    ‖F.multiplier (fold V z i (Region.pull e u)) -
      F.multiplier (fold V z i (Region.pull e v))‖ ≤ 2*‖u-v‖ := by
  rw [← map_sub,← map_sub,← map_sub]
  refine (F.clip_le _).trans ?_
  rw [one_mul]
  exact (fold_bound _ _ _ _).trans (by rw [Region.norm_pull])

def arrivalPhase (e : Plane ≃ᵢ Plane) (ξ : Plane) (t h : ℝ) :=
  Hexagon.Packet.phase (-t*‖ξ‖/h) * shiftPhase e h ξ

lemma arrivalPhase_norm (e : Plane ≃ᵢ Plane) (ξ : Plane) (t h : ℝ) :
    ‖arrivalPhase e ξ t h‖ = 1 := by
  rw [arrivalPhase,shiftPhase,norm_mul,norm_phase,norm_phase,mul_one]

def propagated (hr : 0 < r) (B D : ℝ) (S : Set 𝓢(Plane,ℂ)) : Set 𝓢(Plane,ℂ) :=
  ⋃ L : Plane ≃ₗᵢ[ℝ] Plane, turn L '' (⋃ a : Frame r (scaleBound B D), a.envelope hr '' S)

theorem propagated_bounded (hr : 0 < r) (B D : ℝ) (hs : Bornology.IsVonNBounded ℂ S) :
    Bornology.IsVonNBounded ℂ (propagated hr B D S) :=
  turn_bounded (envelope_family hr _ hs)

theorem developed_travel (hr : 0 < r) (B D : ℝ) (hs : Bornology.IsVonNBounded ℂ S) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ D → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r B →
      ∀ g ∈ S, ∀ (e : Plane ≃ᵢ Plane), ∃ f ∈ propagated hr B D S,
        ‖Region.pull e (wave t (packet g hh x ξ)) -
          arrivalPhase e ξ t h • packet f hh (e.symm (center x ξ t))
            (e.toRealLinearIsometryEquiv.symm ξ)‖ ≤ M*h^q := by
  obtain ⟨M,hm,hM⟩ := travel_family hr B D hs q
  refine ⟨M,hm,?_⟩
  filter_upwards [hM] with h h₁ hh t ht x ξ hξ g hg e
  obtain ⟨a,_,_,_,ha⟩ := h₁ hh t ht x ξ hξ
  refine ⟨turn e.toRealLinearIsometryEquiv (a.envelope hr g),mem_iUnion.mpr
    ⟨_,_,mem_iUnion.mpr ⟨a,g,hg,rfl⟩,rfl⟩,?_⟩
  rw [arrivalPhase,mul_smul,←pull_packet,←map_smul,←map_sub,Region.norm_pull]
  exact ha g hg

open Shear.Billiard.Angular

lemma lift_coordinates {K : Body} {x ξ p v y u : Plane} {t : ℝ} {c w : List (Fin n)}
    (J : Lift z K x ξ c p v) (hw : PhysicalSweep z K p v t w y u) :
    (Shear.Path.iso z (c++w)).symm (center x ξ t) = y ∧
    (Shear.Path.iso z (c++w)).toRealLinearIsometryEquiv.symm ξ = ‖ξ‖ • u := by
  constructor
  · exact (Shear.Path.iso z (c++w)).symm_apply_eq.mpr (J.endpoint hw.sweep).symm
  apply (Shear.Path.iso z (c++w)).toRealLinearIsometryEquiv.symm_apply_eq.mpr
  change ξ = (Shear.Path.iso z (c++w)).toRealLinearIsometryEquiv (‖ξ‖ • u)
  rw [map_smul,J.velocity hw.sweep,Shear.Billiard.Angular.radial]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

