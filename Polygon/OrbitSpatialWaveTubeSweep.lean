import Polygon.OrbitSpatialWaveTubeTerminal
import Polygon.OrbitRouteMovingFlight
import Polygon.OrbitRouteMovingSeam

/-! # The terminal disk in unfolded and physical coordinates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b : ℝ} {C : Cutoff}

open OrbitMark Shear.Billiard Shear.Billiard.Angular
variable {n : ℕ} [NeZero n]

theorem band_sweep_view (hr : 0 < r) (hc : Away C) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ T → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let W := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := bandSeed hr hc g hh x ξ
      ∃ a : Frame r (scaleBound R T), a.ξ = ξ ∧ a.s = 2*π*√h ∧ a.t = -t*(2*π)^2 ∧
      ∀ {z : space n} {K : Body} {c w : List (Fin n)} {p u y v : Plane},
      Lift z K x ξ c p u → PhysicalSweep z K p u t w y v →
      let e := Shear.Path.iso z (c++w)
      let σ := (-1:ℂ)^(c++w).length
      let β := Hexagon.Packet.phase (-t*‖ξ‖/h) * offset e h ξ
      let G := packet (rotate e (a.filtered hr hc g)) hh y (‖ξ‖ • v)
      ‖σ*β‖ = 1 ∧ ∀ i : Option (Fin n),
        ‖view K z (c++w) i (W.position d t) - (σ*β) • fold (room K) z i G‖ ≤ C*h^q := by
  obtain ⟨M,hM,hm⟩ := band_tube_position hr hc R T g m hb q
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [hm] with h he hh t ht x ξ hξ W d
  obtain ⟨a,ha,hs,ht',hp⟩ := he hh t ht x ξ hξ
  refine ⟨a,ha,hs,ht',?_⟩
  intro z K c w p u y v J S e σ β G
  have hn := norm_pos_iff.mp (hr.trans_le hξ.1)
  have hu := packet_endpoint J S hn (a.filtered hr hc g) hh
  have hσ : ‖σ‖ = 1 := by simp [σ]
  have hβ : ‖β‖ = 1 := by unfold β; rw [norm_mul,norm_phase,offset,norm_phase,one_mul]
  refine ⟨by rw [norm_mul,hσ,hβ,one_mul],fun i => ?_⟩
  change ‖σ • fold (room K) z i (Region.pull e (W.position d t)) -
    (σ*β) • fold (room K) z i G‖ ≤ _
  rw [mul_smul,←smul_sub,norm_smul,hσ,one_mul,←map_smul,←map_sub,mul_assoc]
  refine (fold_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he' : β • G = Region.pull e (Hexagon.Packet.phase (-t*‖ξ‖/h) •
      packet (a.filtered hr hc g) hh (center x ξ t) ξ) := by
    rw [map_smul,hu]
    exact mul_smul _ _ _
  rw [he',←map_sub,Region.norm_pull]
  exact hp


end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

