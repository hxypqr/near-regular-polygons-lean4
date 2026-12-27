import Polygon.OrbitWordParamRegular

/-! # A jointly smooth branch of the anchored Morse inverse near every admissible configuration -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff

/-- Keep the length, cut and frequency variables as parameters in the inverse
function theorem. This gives both inverse identities in a common neighborhood. -/
theorem joint_branch {l s : Arms m} {p : ℝ}
    (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) :
    ∃ g : Config m → V m → V m,
      ∀ᶠ z in 𝓝 (((l,s,p),0) : Config m × V m),
        g z.1 (forward z.1 z.2) = z.2 ∧ forward z.1 (g z.1 z.2) = z.2 ∧
        ContDiffAt ℝ ∞ (Function.uncurry g) z ∧ (fderiv ℝ (g z.1) z.2).det ≠ 0 := by
  let z₀ : Config m × V m := ((l,s,p),0)
  let F := fun z : Config m × V m => (z.1,forward z.1 z.2)
  have h₀ : F z₀ = z₀ := Prod.ext rfl (transform_zero _)
  have he := forward_regular hs hp
  obtain ⟨hf,hd⟩ := he.self_of_nhds
  have hF : ContDiffAt ℝ ∞ F z₀ := contDiffAt_fst.prodMk hf
  obtain ⟨e,hD⟩ := full_invertible hf hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let G := hF.localInverse hD hn
  let g := fun (c : Config m) (v : V m) => (G (c,v)).2
  have hG : ContDiffAt ℝ ∞ G z₀ := by
    simpa only [h₀] using hF.to_localInverse hD hn
  have hG₀ : G z₀ = z₀ := by simpa only [h₀] using hF.localInverse_apply_image hD hn
  have hGF : ∀ᶠ z in 𝓝 z₀, G (F z) = z :=
    (hF.hasStrictFDerivAt' hD hn).eventually_left_inverse
  have hFG : ∀ᶠ z in 𝓝 z₀, F (G z) = z := by
    simpa only [h₀] using! (hF.hasStrictFDerivAt' hD hn).eventually_right_inverse
  have hr : ∀ᶠ z in 𝓝 z₀, forward z.1 (g z.1 z.2) = z.2 := by
    filter_upwards [hFG] with z hz
    have h₁ : (G z).1 = z.1 := by have h := congrArg Prod.fst hz; exact h
    have h₂ : forward (G z).1 (G z).2 = z.2 := congrArg Prod.snd hz
    rw [h₁] at h₂
    exact h₂
  have hc : ∀ᶠ z in 𝓝 z₀, ContinuousAt G z :=
    ((hG.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.continuousAt
  have ht : Tendsto G (𝓝 z₀) (𝓝 z₀) := by simpa only [hG₀] using hG.continuousAt.tendsto
  refine ⟨g,?_⟩
  filter_upwards [hGF,hFG,hr.eventually_nhds,hc,ht.eventually he] with z hl hz hr' hc' hf'
  refine ⟨congrArg Prod.snd hl,hr'.self_of_nhds,?_⟩
  have h₁ : (G z).1 = z.1 := by have h := congrArg Prod.fst hz; exact h
  have hg : (z.1,g z.1 z.2) = G z := Prod.ext h₁.symm rfl
  have hj : ContDiffAt ℝ ∞ (Function.uncurry forward) (z.1,g z.1 z.2) ∧
      (fderiv ℝ (forward z.1) (g z.1 z.2)).det ≠ 0 := by
    rw [hg]
    exact ⟨hf'.1,by have h := hf'.2; rw [h₁] at h; exact h⟩
  exact inverse_smooth hj.1 hj.2 hc'.snd hr'

end Polygon.Transfer.NormalForm
