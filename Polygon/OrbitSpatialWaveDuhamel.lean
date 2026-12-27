import Polygon.OrbitSpatialWaveFinite

/-! # The initial velocity defect and the full second-order mass-space estimate -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology
open scoped InnerProductSpace
variable {K : Body} {T t : ℝ}

def partialWave (s : Finset ℕ) (u : Mass K) :=
  ∑ i ∈ s, coeff K i u • basis K i

def VelocityError (u v e : Mass K) :=
  ∀ i, coeff K i v = -(speed K i:ℂ) * Complex.I * coeff K i u + coeff K i e

variable {u v g : ℝ → Mass K} {e : Mass K}

lemma partialWave_limit (a : Mass K) :
    Tendsto (fun n => partialWave (Finset.range n) a) atTop (𝓝 a) := by
  simpa only [partialWave,coeff,HilbertBasis.repr_apply_apply] using
    ((basis K).hasSum_repr a).tendsto_sum_nat

lemma terminal (s : Finset ℕ) (T : ℝ) (u v : ℝ → Mass K) :
    probe s T u v T = partialWave s (u T) := by
  simp [probe,test,fiber,partialWave]

lemma start_error (s : Finset ℕ) (ht : 0 ≤ T) (a : Mass K) (hv : VelocityError a (v 0) e) :
    ‖probe s T u v 0 - partialWave s (U K T a)‖ ≤ ‖u 0 - a‖ + T*‖e‖ := by
  have hb (i : ℕ) : ‖(↑(fiber (speed K i) T) : ℂ)‖ ≤ T := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact fiber_bound (pos K i) ht
  have hc (i : ℕ) : ‖(↑(cos (T * speed K i)) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have h₁ := finite_bound s _ zero_le_one hc (u 0 - a)
  rw [one_mul] at h₁
  have h₂ := finite_bound s _ ht hb e
  refine le_trans (le_of_eq (congrArg norm ?_))
    ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  rw [probe,partialWave,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he : coeff K i (U K T a) = phase (-T*speed K i) * coeff K i a :=
    Window.diagonal_coord _ (U_basis K T) _ _
  have hs : coeff K i (u 0 - a) = coeff K i (u 0) - coeff K i a := inner_sub_right ..
  rw [←sub_smul,←add_smul,test,sub_zero,hv i,he,←free_phase (pos K i),hs]
  congr 1
  ring

theorem Forced.duhamel (H : Forced K T u v g) (ht : 0 ≤ T) (a : Mass K)
    (hv : VelocityError a (v 0) e) {ε : ℝ} (he : ∀ t ∈ Icc (0:ℝ) T, ‖g t‖ ≤ ε) :
    ‖u T - U K T a‖ ≤ T*ε*T + (‖u 0 - a‖ + T*‖e‖) := by
  apply le_of_tendsto ((partialWave_limit (u T)).sub (partialWave_limit (U K T a))).norm
  filter_upwards with n
  rw [←terminal (Finset.range n) T u v]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (probe (Finset.range n) T u v 0) _).trans
    (add_le_add (H.finite _ ht he) (start_error _ ht a hv))

end Polygon.Hexagon.Packet.Spectral.Evolution
