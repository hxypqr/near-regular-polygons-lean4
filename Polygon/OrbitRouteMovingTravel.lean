import Polygon.OrbitRouteMovingSchwartz
import Polygon.OrbitHexWaveSommerfeldMovingRapid

/-! # Uniform free-wave errors for a bounded family of incident profiles -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {r R : ℝ} {S : Set 𝓢(Plane,ℂ)}

theorem moment_family (hs : Bornology.IsVonNBounded ℂ S) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, (∫ η, moment g k η) ≤ M := by
  obtain ⟨A,hA,ha⟩ := bounded_jets hs (k*2+4) 0
  obtain ⟨B,hB,hb⟩ := bounded_derivatives hs 0 0
  refine ⟨∫ η, A*B*weight η,integral_nonneg (fun η =>
    mul_nonneg (by positivity) (weight_nonneg η)),fun g hg => ?_⟩
  apply integral_mono (moment_integrable g k) (weight_int.const_mul (A*B))
  intro η
  have h₁ := ha g hg η
  have h₂ := hb g hg η
  rw [norm_iteratedFDeriv_zero,pow_add] at h₁
  rw [norm_iteratedFDeriv_zero,pow_zero,one_mul] at h₂
  rw [le_weight_iff,moment,mul_pow,←pow_mul]
  have h₃ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg η) (by simp : ‖η‖ ≤ 1+‖η‖) (k*2))
      (show 0 ≤ (1+‖η‖)^4 by positivity)) (norm_nonneg (g η))).trans h₁
  exact le_trans (le_of_eq (by ring)) (mul_le_mul h₃ h₂ (norm_nonneg _) hA)

theorem cutoff_loss_family (hr : 0 < r) (hs : Bornology.IsVonNBounded ℂ S) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1 → ∀ T : ℝ, ∀ x ξ : Plane,
      let v := wave T (packet g hh x ξ)
      ‖v-localized hr h ξ v‖ ≤ C*h^q := by
  obtain ⟨k,_,hk⟩ := sufficient_order (by norm_num : (0:ℝ) < 1/2) 0 q
  rw [add_zero] at hk
  obtain ⟨M,hM,hm⟩ := moment_family (hs.image (fourierCLM ℂ 𝓢(Plane,ℂ))) k
  let C := 2*(8*(2*π)/r)^k * √M
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun g hg h hh hu T x ξ => ?_⟩
  let v := wave T (packet g hh x ξ)
  have ht : ‖v-localized hr h ξ v‖ ≤ 2*(8*(2*π*√h)/r)^k * √M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hM]
    exact (loss_moment hr hh x ξ T g k).trans
      (mul_le_mul_of_nonneg_left (hm _ ⟨g,hg,rfl⟩) (sq_nonneg _))
  refine ht.trans ?_
  rw [show 8*(2*π*√h)/r = 8*(2*π)/r*√h by ring,mul_pow,
    Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hh.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh hu hk) hC)
  unfold C
  exact le_of_eq (by ring)

theorem travel_family (hr : 0 < r) (R T : ℝ) (hs : Bornology.IsVonNBounded ℂ S) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ T → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      ∃ a : Frame r (scaleBound R T), a.ξ = ξ ∧ a.s = 2*π*√h ∧ a.t = -t*(2*π)^2 ∧
        ∀ g ∈ S, ‖wave t (packet g hh x ξ) -
          phase (-t*‖ξ‖/h) • packet (a.envelope hr g) hh (center x ξ t) ξ‖ ≤ C*h^q := by
  obtain ⟨C,hC,hc⟩ := cutoff_loss_family hr hs q
  refine ⟨C,hC,?_⟩
  filter_upwards [scales hr] with h ha hh t ht x ξ hξ
  let a : Frame r (scaleBound R T) := ⟨ξ,2*π*√h,-t*(2*π)^2,
    ⟨hξ.1,hξ.2.trans (le_max_left _ _)⟩,ha.2.2,by
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (2*π))]
      exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_max_right _ _)⟩
  refine ⟨a,rfl,rfl,rfl,fun g hg => ?_⟩
  have he := hc g hg h hh ha.2.1 t x a.ξ
  dsimp only at he
  rw [localized_wave hr a g hh t rfl rfl] at he
  exact he

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

