import Polygon.OrbitWordPhase
import Polygon.OrbitWordHessian

/-! The lifted stationary density, before cancelling the Hessian
against the radial factors, and its reduction to the angular weight. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset MeasureTheory

namespace Circuit
variable {n r : ℕ} [NeZero n] [NeZero r] (C : Circuit n r)

def principal (s : Fin r → ℝ) (η : Fin r → Bool) (ρ : ℝ) :=
  (-1:ℝ)^(C.hits + ∑ i, (η i).toNat) *
    ((∏ i, cone n (C.angle i (η i)) / √(s i * ((C.legs i).length 0 - s i))) /
      √|(C.normalHessian s ρ).det|)

theorem principal_eq {s : Fin r → ℝ} (hs : C.Cuts s) (b : Cutoff) (ρ : ℝ) :
    b.chi r ρ * ∑ η, C.principal s η ρ = C.W * b.band.weight ρ := by
  by_cases hw : b.band.weight ρ = 0
  · simp [Cutoff.chi,hw]
  have hp := b.band.positive_freq ρ hw
  rw [mul_sum,← C.sheet_sum,sum_mul]
  apply sum_congr rfl
  intro η _
  rw [principal,C.normal_density hs hp η,C.principal_weight b hs η ρ]

theorem stationary_integral {s : Fin r → ℝ} (hs : C.Cuts s) (b : Cutoff) (d : ℕ) (v : ℝ) :
    (∫ ρ, b.chi r ρ * (∑ η, C.principal s η ρ) * cos (ρ*v-(d:ℝ)*(π/2))) =
      C.stationary b d s v := by
  rw [C.stationary_eq b d hs v,Wave.Band.profile,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ρ
  rw [C.principal_eq hs b ρ,Wave.Band.kernel]
  simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero,mul_assoc]

end Circuit
end Transfer
end Polygon
