import Polygon.OrbitHexWaveSommerfeldMovingSweep
import Polygon.OrbitHexWaveSommerfeldMovingSpace

/-! Truncate any terminal packet to a smooth or measurable spatial window. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


open OrbitMark Shear.Billiard Shear.Billiard.Angular Tail
variable {n : ℕ} [NeZero n] {b : ℝ}

theorem truncate (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1 → ∀ a : Frame r R,
      ∀ e : Plane ≃ᵢ Plane, ∀ y v : Plane, ∀ F : FilterMask,
      (∀ z, dist z y < b*h^angleExponent m → F.f z = 1) →
      let w := packet (rotate e (a.envelope hr g)) hh y v
      ‖w - F.clip w‖ ≤ C*h^q := by
  obtain ⟨M,hM,hm⟩ := oriented_tail hr R g m 0 hb q
  have hi : 0 ≤ ∫ z, weight z := integral_nonneg weight_nonneg
  refine ⟨2*M*√(∫ z, weight z),by positivity,fun h hh hu a e y v F hF => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [show 2*M*√(∫ z, weight z)*h^q = 2*(M*h^q)*√(∫ z, weight z) by ring,
    mul_pow,Real.sq_sqrt hi]
  apply away_state hh y v F hF
  intro η hη
  simpa only [norm_iteratedFDeriv_zero] using hm h ⟨hh,hu⟩ a e η hη

theorem sweep_cut (hr : 0 < r) (R T : ℝ) (g : 𝓢(Plane, ℂ)) (m : ℕ)
    (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ T → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      ∃ a : Frame r (scaleBound R T), a.ξ = ξ ∧ a.s = 2*π*√h ∧ a.t = -t*(2*π)^2 ∧
      ∀ {z : space n} {K : Body} {c w : List (Fin n)} {p u y v : Plane},
      Lift z K x ξ c p u → PhysicalSweep z K p u t w y v →
      let e := Shear.Path.iso z (c++w)
      ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ F : FilterMask,
      (∀ z, dist z y < b*h^angleExponent m → F.f z = 1) →
        ‖Region.pull e (wave t (packet g hh x ξ)) -
          d • F.clip (packet (rotate e (a.envelope hr g)) hh y (‖ξ‖ • v))‖ ≤ C*h^q := by
  obtain ⟨M,hM,hm⟩ := sweep_travel (n:=n) hr R T g q
  obtain ⟨B,hB,hb'⟩ := truncate hr (scaleBound R T) g m hb q
  refine ⟨M+B,by positivity,?_⟩
  filter_upwards [hm,scales hr] with h he hu hh t ht x ξ hξ
  obtain ⟨a,ha,hs,ht',ha'⟩ := he hh t ht x ξ hξ
  refine ⟨a,ha,hs,ht',?_⟩
  intro z K c w p u y v J S e
  obtain ⟨d,hd,hv⟩ := ha' J S
  refine ⟨d,hd,fun F hF => ?_⟩
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hv ?_)
  rw [←smul_sub,norm_smul,hd,one_mul]
  exact hb' h hh hu.2.1 a e y _ F hF

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

