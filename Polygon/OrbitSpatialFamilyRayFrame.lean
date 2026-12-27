import Polygon.OrbitSpatialWaveTubeBridge
import Polygon.OrbitSpatialFamilyFilter

/-! # The reflected terminal envelope is independent of auxiliary frame choices -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray FourierTransform
open scoped ContDiff SchwartzMap

variable {r R : ℝ} {C : Cutoff}

open OrbitMark Shear.Billiard Shear.Billiard.Angular
variable {n : ℕ} [NeZero n] {b : ℝ}

theorem frame_exists (hr : 0 < r) (R T : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T → ∀ ξ : Plane, ‖ξ‖ ∈ Icc r R →
      ∃ a : Frame r (scaleBound R T), a.ξ = ξ ∧ a.s = 2*π*√h ∧ a.t = -t*(2*π)^2 := by
  filter_upwards [scales hr] with h hs t ht ξ hξ
  refine ⟨⟨ξ,2*π*√h,-t*(2*π)^2,⟨hξ.1,hξ.2.trans (le_max_left _ _)⟩,hs.2.2,?_⟩,rfl,rfl,rfl⟩
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (2*π))]
  exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_max_right _ _)

theorem Frame.unique {a b : Frame r R} (h₁ : a.ξ = b.ξ) (h₂ : a.s = b.s)
    (h₃ : a.t = b.t) : a = b := by
  cases a
  cases b
  simp only at h₁ h₂ h₃
  subst_vars
  rfl

set_option maxHeartbeats 600000 in
theorem band_packet_gap_for (hr : 0 < r) (hc : Away C) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ T → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let W := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := bandSeed hr hc g hh x ξ
      let f := W.position (seed hr g hh x ξ) 0
      ∀ {z : space n} {K : Body} {c w : List (Fin n)} {p u y v : Plane},
      Lift z K x ξ c p u → PhysicalSweep z K p u t w y v →
      ∀ a : Frame r (scaleBound R T), a.ξ = ξ → a.s = 2*π*√h → a.t = -t*(2*π)^2 →
      let e := Shear.Path.iso z (c++w)
      let β := (-1:ℂ)^(c++w).length * (Hexagon.Packet.phase (-t*‖ξ‖/h) * offset e h ξ)
      let G := rotate e (a.filtered hr hc g)
      ‖β‖ = 1 ∧
        ∀ (i j : Option (Fin n)) (A : Ambient →L[ℂ] Ambient), ‖A‖ ≤ B →
        ‖β • fold (room K) z j (packet G hh y (‖ξ‖ • v)) -
          A (view K z c i (packet g hh x ξ))‖ ≤
        ‖view K z (c++w) j (W.position d t) - A (view K z c i f)‖ + M*h^q := by
  obtain ⟨M,hM,hm⟩ := tube_launch (n:=n) hr R g m hb q
  obtain ⟨N,hN,hn⟩ := band_sweep_view (n:=n) hr hc R T g m hb q
  refine ⟨N + |B| * M,by positivity,?_⟩
  filter_upwards [hm,hn] with h he hu hh t ht x ξ hξ W d f z K c w p u y v J H
  obtain ⟨a',h₁,h₂,h₃,hv⟩ := hu hh t ht x ξ hξ
  intro a ha hs ht'
  have hh' := Frame.unique (h₁.trans ha.symm) (h₂.trans hs.symm) (h₃.trans ht'.symm)
  subst a'
  let e := Shear.Path.iso z (c++w)
  let β := (-1:ℂ)^(c++w).length * (Hexagon.Packet.phase (-t*‖ξ‖/h) * offset e h ξ)
  let G := rotate e (a.filtered hr hc g)
  obtain ⟨hβ,hg⟩ := hv J H
  refine ⟨hβ,?_⟩
  intro i j A hA
  have hp : ‖A (view K z c i f) - A (view K z c i (packet g hh x ξ))‖ ≤ |B| * (M*h^q) := by
    rw [←map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul (hA.trans (le_abs_self _))
      (he hh x ξ hξ K z c i) (norm_nonneg _) (abs_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (view K z (c++w) j (W.position d t)) _).trans ?_
  rw [norm_sub_rev (β • _)]
  refine (add_le_add (hg j) ((norm_sub_le_norm_sub_add_norm_sub _
    (A (view K z c i f)) _).trans (add_le_add le_rfl hp))).trans_eq ?_
  ring


end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
