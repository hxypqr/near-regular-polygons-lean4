import Polygon.OrbitSpatialWaveTube
import Polygon.OrbitHexWaveSommerfeldMovingClip

/-! # Position of a travelling, windowed seed in the plane -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


variable {r b : ℝ}

def tubeMask (x ξ : Plane) (hr : 0 < r) (t : ℝ) : FilterMask where
  f := (tube x ξ r hr).a t
  measurable := (tube_smooth x ξ hr t).continuous.aestronglyMeasurable
  bounded := Eventually.of_forall fun p => by
    change ‖(↑(unitTaper (scaledPoint x ξ r t p)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg unitTaper.nonneg]
    exact unitTaper.le_one

lemma rotate_self (g : 𝓢(Plane,ℂ)) : rotate (IsometryEquiv.refl Plane) g = g := by
  exact SchwartzMap.ext fun z => by
    rw [rotate_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply]
    change g (z-0) = g z
    rw [sub_zero]

theorem tube_position (hr : 0 < r) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let w := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := seed hr g hh x ξ
      ∀ t : ℝ, |t| ≤ T →
      ‖w.position d t - wave t (packet g hh x ξ)‖ ≤ C*h^q := by
  obtain ⟨M,hM,hm⟩ := travel hr R T g q
  obtain ⟨B,hB,hb'⟩ := truncate hr (scaleBound R T) g m (show 0 < b/4 by positivity) q
  refine ⟨B+M,by positivity,?_⟩
  filter_upwards [hm,scales hr] with h he hu hh x ξ hξ w d t ht
  obtain ⟨a,ha,hs,ht',hail⟩ := he hh t ht x ξ hξ
  let ρ := b*h^angleExponent m
  have hρ : 0 < ρ := by unfold ρ; positivity
  let F := tubeMask x ξ hρ t
  let G := packet (a.envelope hr g) hh (center x ξ t) ξ
  let c := Hexagon.Packet.phase (-t*‖ξ‖/h)
  have hf (z : Plane) (hz : dist z (center x ξ t) < b/4*h^angleExponent m) : F.f z = 1 :=
    (tube_inner x ξ hρ t (by unfold ρ; linarith)).1
  have hw := hb' h hh hu.2.1 a (IsometryEquiv.refl Plane) _ ξ F hf
  rw [rotate_self] at hw
  have hpos : w.position d t = c • F.clip G := by
    apply Lp.ext
    filter_upwards [w.position_ae d t,Lp.coeFn_smul c (F.clip G),
      F.clip_ae G,packet_ae (a.envelope hr g) hh (center x ξ t) ξ] with p hp hc hf' hg
    have hseed := seed_field hr a g hh t hs ht' x p
    rw [ha] at hseed
    change d.field t p = c * _ at hseed
    change G p = _ at hg
    rw [hp,Windowed.pos,hseed,hc,Pi.smul_apply,hf',hg,smul_eq_mul]
    exact mul_left_comm _ _ _
  rw [add_mul,hpos,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c • G) _).trans ?_
  rw [add_comm,←smul_sub,norm_smul,show ‖c‖ = 1 from norm_phase _,one_mul]
  exact add_le_add hw hail

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

