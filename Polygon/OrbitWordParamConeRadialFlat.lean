import Polygon.OrbitWordParamConeRadialResidual

/-! # Radial nonstationary transfer for one angular pulse and one direct pulse -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Metric Transfer.NormalForm.Cone
variable {f g : ℝ → ℂ} {M B : ℝ}


theorem radial_flat {ε : ℝ} (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ W V : Slab, r+s-d < W.lo → W.hi < r+s+d →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ ∈ Ioc (0:ℝ) (π/2), ∀ α ∈ Ioo (0:ℝ) (π-δ), ∀ β ∈ Ioo (0:ℝ) (π-δ),
      ∀ (g : ℝ → ℂ) (x D : ℝ → ℝ), Measurable g → Measurable x → Measurable D →
      ∀ M : ℝ, 0 ≤ M → (∀ t ∈ Ioc (0:ℝ) 1, ‖g t‖ ≤ M) →
      (∀ t ∈ Ioc (0:ℝ) 1, x t ∈ closedBall r d) →
      ∀ y ∈ closedBall s d, ∀ h ∈ Ioc (0:ℝ) 1, ∀ p q : ℝ, |p| ∈ Icc a b → |q| ∈ Icc a b →
      ∀ T T' B : ℝ, 0 ≤ B →
      (∀ u : ℝ, |u-1| < ε → ‖∫ t in (0:ℝ)..1,
        g t * W.planar (chord (x t) y u) h p T * V.planar (D t) h q T'‖ ≤ B) →
      ‖∫ t in (0:ℝ)..1, g t * W.radialPair δ α β (x t) y h p T *
        V.planar (D t) h q T'‖ ≤ 38*B + C*M*h^k := by
  obtain ⟨d,hd,hh⟩ := localized hr hs hε
  refine ⟨d,hd,fun W V hl hu a b ha hb k => ?_⟩
  obtain ⟨E,hE,he⟩ := hh W hl hu a ha (k+1)
  obtain ⟨R,hR,hf⟩ := tested_cost W
  obtain ⟨S,hS,hv⟩ := V.planar_cost
  refine ⟨E*(S*(1+b)),by positivity,?_⟩
  intro δ hδ α hα β hβ g x D hg hx hD M hM hg' hx' y hy h hp p q hu hv' T T' B hB htest
  have hnorm (t : ℝ) := planar_abs V (D t) h q T'
  simp_rw [hnorm] at htest ⊢
  obtain ⟨hi,hm⟩ := angles_mass hδ hα hβ
  have hi' := finite_interval hg hg'
  have ht := tested_flat hi hm W V hg hi' hx (y:=fun _ => y) measurable_const hD.abs
    (fun t => abs_nonneg _) h p q T T' hB htest
  have h₀ := hp.1
  refine residual ?_ ht (by positivity) ?_
  · apply with_pulse V _ hD.abs (fun _ => abs_nonneg _) h q T'
    apply finite_interval (hg.mul (tested_meas _ ε _ hx measurable_const h p T))
      (M:=M*(R*(1+|p/h|)))
    intro t ht
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hg' t ht) (hf hi hm _ _ _ _ _ _) (norm_nonneg _) hM
  intro t ht
  have hc := he _ hδ _ hα _ hβ _ (hx' _ ht) _ hy h hp.1 _ hu.1 T
  have hd' := Transfer.NormalForm.Sectors.Beam.scale_cost hR hp hu.2
    (hf hi hm ε (x t) y h p T)
  have he' := Transfer.NormalForm.Sectors.Beam.scale_cost hS hp hv'.2
    (hv _ (abs_nonneg (D t)) h q T')
  have hz (u : ℂ) : ‖u-u‖ ≤ 0*h^(k+1) := by simp
  simpa only [tested,mul_zero,add_zero] using pair_cost hp.1 (by positivity : 0 ≤ R*(1+b))
    hE k (hg' t ht) hc (hz _) hd' he'
end Polygon.CornerRate.Sector.Radial
