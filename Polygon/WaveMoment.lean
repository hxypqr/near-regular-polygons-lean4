import Polygon.WaveAveraging
import Polygon.WaveTrial
import Polygon.WaveModel

/-! Rescaled length-variation moments from spectral tests.
For a fixed target order d, work with the real part obtained after removing
the common complex amplitude and multiplying by exp(-i d π/2). The limiting
profile is then the shifted cosine transform of a positive band.
The wave approximation, derivative loss, and heat-to-spectral-test transfer
are the analytic inputs. None of the input estimates is a jet limit. -/
noncomputable section
namespace Polygon.Wave
open Module Filter Finset
open scoped ContDiff Topology

variable {E U Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [Fintype Γ] {d k : ℕ}

/-- Uniform line estimates at the orders used in the wave argument. -/
structure Estimates (B : ℝ → E → ℝ) (W : Γ → ℝ) (ξ : Γ → Dual ℝ E)
    (b : Band) (d : ℕ) (p : ℝ) : Prop where
  smooth : ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiffAt ℝ ∞ (B h) 0
  approximation : ∀ x, Small (fun h => B h ∘ line x - modelLine W ξ b d x)
  derivatives : ∀ x, Loss p (fun h => B h ∘ line x - modelLine W ξ b d x)

variable {B : ℝ → E → ℝ} {W : Γ → ℝ} {ξ : Γ → Dual ℝ E} {b : Band} {p : ℝ}

theorem Estimates.line_limit (e : Estimates B W ξ b d p) (j : ℕ) (x : E) :
    Tendsto (fun h => part (B h) j x) (𝓝[>] 0)
      (𝓝 (coeff (modelLine W ξ b d x) j)) := by
  have ht := (taylor_decay (e.approximation x) (e.derivatives x) j).add_const
    (coeff (modelLine W ξ b d x) j)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [e.smooth] with h hs
  have hB := hs.of_le (show (j : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hM := (contDiff_infty.mp (model_smooth W ξ b d x) j).contDiffAt (x := 0)
  rw [← coeff_line hB, coeff, coeff, coeff,
    iteratedDerivWithin_sub (Set.left_mem_Icc.mpr zero_le_one) (uniqueDiffOn_Icc zero_lt_one)
      (smooth_line hB x).contDiffWithinAt hM.contDiffWithinAt, sub_div, sub_add_cancel]

variable [FiniteDimensional ℝ E]

/-- Exact limiting scalar after applying an arbitrary linear functional on jets. -/
theorem Estimates.limit (e : Estimates B W ξ b d p) (Λ : Dual ℝ (E → ℝ))
    (hd : d ≤ k) (ht : ∀ j ≤ k, d < j → ∀ η, symbol Λ j η = 0) :
    Tendsto (fun h => Λ (jet k (trial d B h))) (𝓝[>] 0)
      (𝓝 (amplitude b d * Λ (moment W ξ d))) := by
  let a (j : ℕ) (x : E) := coeff (modelLine W ξ b d x) j
  have he : a d = amplitude b d • moment W ξ d := funext (model_coeff W ξ b d)
  have ha : Grid.Degree d (a d) := by
    rw [he]
    exact .scale _ (moment_degree W ξ d)
  have h := rescaled_limit Λ (a := fun t => part (B t)) (b := a)
    (fun _ j _ => part_degree _ j) ha (fun j _ => e.line_limit j)
  rw [he, map_smul, smul_eq_mul] at h
  exact h.congr' (apply_trial Λ hd ht e.smooth).symm

theorem Estimates.vanish (e : Estimates B W ξ b d p) (Λ : Dual ℝ (E → ℝ))
    (hd : d ≤ k) (ht : ∀ j ≤ k, d < j → ∀ η, symbol Λ j η = 0)
    (hz : ∀ᶠ h in 𝓝[>] (0:ℝ), Λ (jet k (trial d B h)) = 0) :
    Λ (moment W ξ d) = 0 := by
  have hzero : Tendsto (fun h => Λ (jet k (trial d B h))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)
  exact (mul_eq_zero.mp (tendsto_nhds_unique (e.limit Λ hd ht) hzero)).resolve_left
    (amplitude_pos b d).ne'

/-- Smooth spectral tests lie in the observed heat span. Only the particular
projected rescalings used here are required. -/
def Transfer (P : Presentation E U k) (a : ℝ → U) (B : ℝ → E → ℝ) (d : ℕ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), P.project (jet k (trial d B h)) ∈
    Submodule.span ℝ (a '' Set.Ioi 0)

theorem moment_vanishing {P : Presentation E U k} {a : ℝ → U} {L : Dual ℝ U}
    (e : Estimates B W ξ b d p) (hw : Transfer P a B d)
    (hd : d ≤ k) (ht : ∀ j ≤ k, d < j → ∀ η, symbol (L.comp P.project) j η = 0)
    (hl : ∀ t, 0 < t → L (a t) = 0) :
    ∑ γ, W γ * symbol (L.comp P.project) d (ξ γ) = 0 := by
  have hs : Submodule.span ℝ (a '' Set.Ioi 0) ≤ L.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨t,ht',rfl⟩
    exact hl t ht'
  rw [← apply_moment]
  apply e.vanish (L.comp P.project) hd ht
  filter_upwards [hw] with h hh
  exact hs hh

end Polygon.Wave

