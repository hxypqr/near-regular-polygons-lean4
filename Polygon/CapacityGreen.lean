import Polygon.StrictGreen
import Polygon.CapacityWeakProduct

/-! Green's product identity for two Dirichlet pairs. First handle
smooth pairs, then use continuity in each variable separately. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Strict MeasureTheory Filter Set
open scoped RealInnerProductSpace

variable {f u v : Plane → ℝ} (M : Multiplier f) (N : Multiplier (lap f))

private lemma gradient_pair (hu : Trials.Smooth u) :
    ∀ᵐ x ∂volume, (pair hu).2 x = grad u x := (vector_mem hu).coeFn_toLp

private lemma scalar_pair (hu : Trials.Smooth u) :
    ∀ᵐ x ∂volume, (pair hu).1 x = u x := (scalar_mem hu).coeFn_toLp

lemma green_gradient (hf : Trials.Smooth f) (hu : Trials.Smooth u) (hv : Trials.Smooth v) :
    ⟪(pair hu).2,M.deriv (pair hv).1⟫ + ⟪M.deriv (pair hu).1,(pair hv).2⟫ =
      ⟪(pair (smooth_mul hu hv)).2,(pair hf).2⟫ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply integral_congr_ae
  filter_upwards [M.deriv_eq (pair hu).1,M.deriv_eq (pair hv).1,scalar_pair hu,scalar_pair hv,
    gradient_pair hu,gradient_pair hv,gradient_pair hf,gradient_pair (smooth_mul hu hv)]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,grad_mul hu hv,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (grad f x) (grad v x),add_comm]

lemma green_lap (hf : Trials.Smooth f) (hu : Trials.Smooth u) (hv : Trials.Smooth v) :
    ⟪(pair hu).1,N.scalar (pair hv).1⟫ =
      ⟪(pair (smooth_mul hu hv)).1,(pair (lap_smooth hf)).1⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [N.scalar_eq (pair hv).1,scalar_pair hu,scalar_pair hv,
    scalar_pair (smooth_mul hu hv),scalar_pair (lap_smooth hf)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅,Pi.mul_apply,Real.inner_apply,Real.inner_apply]
  ring

theorem green_pairs (hf : Trials.Smooth f) {A : Body} {z w : Strict.Pair}
    (hz : z ∈ H0 A) (hw : w ∈ H0 A) :
    ⟪z.2,M.deriv w.1⟫ = -⟪M.deriv z.1,w.2⟫ - ⟪z.1,N.scalar w.1⟫ := by
  have hc (p : Strict.Pair) : IsClosed {b : Strict.Pair |
      ⟪b.2,M.deriv p.1⟫ = -⟪M.deriv b.1,p.2⟫ - ⟪b.1,N.scalar p.1⟫} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (tests A : Set Strict.Pair)) ?_ (hc w) hz
  rintro _ ⟨u,hu,_,rfl⟩
  have hd : IsClosed {b : Strict.Pair | ⟪(pair hu).2,M.deriv b.1⟫ =
      -⟪M.deriv (pair hu).1,b.2⟫ - ⟪(pair hu).1,N.scalar b.1⟫} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (tests A : Set Strict.Pair)) ?_ hd hw
  rintro _ ⟨v,hv,_,rfl⟩
  change ⟪(pair hu).2,M.deriv (pair hv).1⟫ =
    -⟪M.deriv (pair hu).1,(pair hv).2⟫ - ⟪(pair hu).1,N.scalar (pair hv).1⟫
  have he := green_gradient M hf hu hv
  rw [green_smooth,← green_lap N hf hu hv] at he
  linarith only [he]

end Polygon.Capacity.Dirichlet
