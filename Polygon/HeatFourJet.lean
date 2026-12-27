import Polygon.HeatSampleFactor
import Polygon.Four

/-! # Uniform short-time expansion in every invariant direction

Expand the coordinate vectors separately and sum the finitely many
bounds. The error now carries the norm of the varying direction. -/
noncomputable section
namespace Polygon.HeatSample
open OrbitFactor Filter Topology Real Finset
variable {ι : Type} [Fintype ι]

theorem uniform_jet (a : ℝ → Row ι)
    (htiny : ∀ v, Four.Expansion (fun t => a t v)) :
    ∃ (p q r : (ι → ℝ) → ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v : ι → ℝ,
        |a t v - (p v + q v * sqrt t + r v * t)| ≤ (C*‖v‖)*exp (-0.30/t) := by
  classical
  let E : ι → ι → ℝ := fun i => Pi.single i 1
  have he (v : ι → ℝ) : ∑ i, v i • E i = v := by
    ext i
    simp [E,Finset.sum_apply,Pi.single_apply]
  unfold Four.Expansion at htiny
  choose p q r C hC h using fun i => htiny (E i)
  let U (f v : ι → ℝ) := ∑ i, v i * f i
  refine ⟨U p,U q,U r,∑ i, C i,sum_nonneg fun i _ => hC i,?_⟩
  filter_upwards [eventually_all.mpr h] with t ht v
  have hv : a t v = ∑ i, v i * a t (E i) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (a t) (he v).symm
  unfold U
  rw [hv,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib,
    sum_mul,sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [show v i * a t (E i) - (v i*p i + v i*q i*sqrt t + v i*r i*t) =
    v i * (a t (E i) - (p i + q i*sqrt t + r i*t)) by ring,
    abs_mul,mul_comm (C i) ‖v‖,mul_assoc]
  exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
    (ht i) (abs_nonneg _) (norm_nonneg _)

end Polygon.HeatSample
