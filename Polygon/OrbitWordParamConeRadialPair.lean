import Polygon.OrbitWordParamConeRadialResidual

/-! # Uniform nonstationary transfer with two actual angular pulses -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Metric Transfer.NormalForm.Cone
variable {f g : ℝ → ℂ} {M B : ℝ}


lemma pair_bound (W : Slab) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Ioc (0:ℝ) (π/2),
      ∀ α ∈ Ioo (0:ℝ) (π-δ), ∀ β ∈ Ioo (0:ℝ) (π-δ), ∀ r s h p T : ℝ,
      ‖W.radialPair δ α β r s h p T‖ ≤ M*(1+|p/h|) := by
  obtain ⟨c,hc,he⟩ := W.planar_cost
  refine ⟨38*c,by positivity,fun δ hd α ha β hb r s h p T => ?_⟩
  obtain ⟨hi,hu⟩ := angles_mass hd ha hb
  have hδ : δ ∈ Ioo (0:ℝ) π := ⟨hd.1,hd.2.trans_lt (half_lt_self pi_pos)⟩
  rw [←(paired_response W hδ α β r s h p T).2]
  refine (norm_integral_le_of_norm_le (hi.mul_const (c*(1+|p/h|))) ?_).trans ?_
  · filter_upwards with v
    rw [response,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (he _ (chord_nonneg ..) _ _ _) (abs_nonneg _)
  rw [integral_mul_const,mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem radial_double {s' ε : ℝ} (hr : 0 < r) (hs : 0 < s) (hs' : 0 < s') (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ W V : Slab, r+s-d < W.lo → W.hi < r+s+d →
      r+s'-d < V.lo → V.hi < r+s'+d →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ ∈ Ioc (0:ℝ) (π/2), ∀ α ∈ Ioo (0:ℝ) (π-δ), ∀ β ∈ Ioo (0:ℝ) (π-δ),
      ∀ δ' ∈ Ioc (0:ℝ) (π/2), ∀ α' ∈ Ioo (0:ℝ) (π-δ'), ∀ β' ∈ Ioo (0:ℝ) (π-δ'),
      ∀ (g : ℝ → ℂ) (x X : ℝ → ℝ), Measurable g → Measurable x → Measurable X →
      ∀ M : ℝ, 0 ≤ M → (∀ t ∈ Ioc (0:ℝ) 1, ‖g t‖ ≤ M) →
      (∀ t ∈ Ioc (0:ℝ) 1, x t ∈ closedBall r d) →
      (∀ t ∈ Ioc (0:ℝ) 1, X t ∈ closedBall r d) →
      ∀ y ∈ closedBall s d, ∀ Y ∈ closedBall s' d,
      ∀ h ∈ Ioc (0:ℝ) 1, ∀ p q : ℝ, |p| ∈ Icc a b → |q| ∈ Icc a b →
      ∀ T T' B : ℝ, 0 ≤ B →
      (∀ u : ℝ, |u-1| < ε → ∀ v : ℝ, |v-1| < ε → ‖∫ t in (0:ℝ)..1,
        g t * W.planar (chord (x t) y u) h p T * V.planar (chord (X t) Y v) h q T'‖ ≤ B) →
      ‖∫ t in (0:ℝ)..1, g t * W.radialPair δ α β (x t) y h p T *
        V.radialPair δ' α' β' (X t) Y h q T'‖ ≤ 38*(38*B) + C*M*h^k := by
  obtain ⟨d,hd,hh⟩ := localized hr hs hε
  obtain ⟨e,he,hh'⟩ := localized hr hs' hε
  refine ⟨min d e,lt_min hd he,fun W V hl hu hl' hu' a b ha hb k => ?_⟩
  have hu₁ := min_le_left d e
  have hu₂ := min_le_right d e
  obtain ⟨E,hE,hf⟩ := hh W (by linarith) (by linarith) a ha (k+1)
  obtain ⟨F,hF,hg⟩ := hh' V (by linarith) (by linarith) a ha (k+1)
  obtain ⟨R,hR,hf'⟩ := tested_cost W
  obtain ⟨P,hP,hg'⟩ := tested_cost V
  obtain ⟨S,hS,hv⟩ := pair_bound V
  refine ⟨E*(S*(1+b))+R*(1+b)*F,by positivity,?_⟩
  intro δ hδ α hα β hβ δ' hδ' α' hα' β' hβ' g x X hm hx hX M hM hm' hx' hX' y hy Y hY
    h hp p q hu hv' T T' B hB htest
  obtain ⟨hi,hm₁⟩ := angles_mass hδ hα hβ
  obtain ⟨hj,hm₂⟩ := angles_mass hδ' hα' hβ'
  have hi' := finite_interval hm hm'
  have ht := tested_pair hi hm₁ hj hm₂ W V hm hi' hx (y:=fun _ => y) measurable_const
    hX (Y:=fun _ => Y) measurable_const h p q T T' hB htest
  have h₀ := hp.1
  refine residual ?_ ht (by positivity) ?_
  · apply finite_interval ((hm.mul (tested_meas _ ε _ hx measurable_const h p T)).mul
      (tested_meas _ ε _ hX measurable_const h q T')) (M:=M*(R*(1+|p/h|))*(P*(1+|q/h|)))
    intro t ht
    simp only [Pi.mul_apply,norm_mul]
    exact mul_le_mul (mul_le_mul (hm' t ht) (hf' hi hm₁ _ _ _ _ _ _) (norm_nonneg _) hM)
      (hg' hj hm₂ _ _ _ _ _ _) (norm_nonneg _) (by positivity)
  intro t ht
  have hc := hf _ hδ _ hα _ hβ _ (closedBall_subset_closedBall hu₁ (hx' _ ht))
    _ (closedBall_subset_closedBall hu₁ hy) h hp.1 _ hu.1 T
  have hd' := hg _ hδ' _ hα' _ hβ' _ (closedBall_subset_closedBall hu₂ (hX' _ ht))
    _ (closedBall_subset_closedBall hu₂ hY) h hp.1 _ hv'.1 T'
  have he' := Transfer.NormalForm.Sectors.Beam.scale_cost hR hp hu.2
    (hf' hi hm₁ ε (x t) y h p T)
  have hj' := Transfer.NormalForm.Sectors.Beam.scale_cost hS hp hv'.2
    (hv _ hδ' _ hα' _ hβ' (X t) Y h q T')
  exact pair_cost hp.1 (by positivity : 0 ≤ R*(1+b)) hE k (hm' t ht) hc hd' he' hj'

end Polygon.CornerRate.Sector.Radial
