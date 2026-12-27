import Polygon.OrbitRouteLiftedPhases
import Polygon.OrbitHexWaveSommerfeldMovingRotate

/-! Propagated packet in the terminal coordinates of any lifted billiard sweep. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


open OrbitMark Shear.Billiard Shear.Billiard.Angular
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
  {c w : List (Fin n)} {x p y : Plane}

/-- A single rigid-motion pullback covers the whole unfolded itinerary.
This is the free plane propagator, in the developed coordinates. -/
theorem packet_endpoint (J : Lift z K x ξ c p u) (S : PhysicalSweep z K p u t w y v)
    (hn : ξ ≠ 0) (g : 𝓢(Plane, ℂ)) (hh : 0 < h) :
    let e := Shear.Path.iso z (c++w)
    Region.pull e (packet g hh (center x ξ t) ξ) =
      offset e h ξ • packet (rotate e g) hh y (‖ξ‖ • v) := by
  apply packet_iso _ _ _ _ _ _ _ (J.endpoint S.sweep)
  rw [map_smul,J.velocity S.sweep,unitDir,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

theorem sweep_travel (hr : 0 < r) (R T : ℝ) (g : 𝓢(Plane, ℂ)) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ T → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      ∃ a : Frame r (scaleBound R T), a.ξ = ξ ∧ a.s = 2*π*√h ∧ a.t = -t*(2*π)^2 ∧
      ∀ {z : space n} {K : Body} {c w : List (Fin n)} {p u y v : Plane},
      Lift z K x ξ c p u → PhysicalSweep z K p u t w y v →
      let e := Shear.Path.iso z (c++w)
      ∃ d : ℂ, ‖d‖ = 1 ∧
        ‖Region.pull e (wave t (packet g hh x ξ)) -
          d • packet (rotate e (a.envelope hr g)) hh y (‖ξ‖ • v)‖ ≤ C*h^q := by
  obtain ⟨C,hC,hc⟩ := travel hr R T g q
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with h he hh t ht x ξ hξ
  obtain ⟨a,ha,hs,ht',hb⟩ := he hh t ht x ξ hξ
  refine ⟨a,ha,hs,ht',?_⟩
  intro z K c w p u y v J S e
  have hn := norm_pos_iff.mp (hr.trans_le hξ.1)
  have ht := packet_endpoint J S hn (a.envelope hr g) hh
  refine ⟨Hexagon.Packet.phase (-t*‖ξ‖/h) * offset e h ξ,?_,?_⟩
  · rw [norm_mul,norm_phase,offset,norm_phase,one_mul]
  rw [mul_smul,←ht,←map_smul,←map_sub,Region.norm_pull]
  exact hb

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

