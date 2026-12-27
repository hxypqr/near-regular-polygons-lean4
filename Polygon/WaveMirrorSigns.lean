import Polygon.WaveMirrorPole

/-! The residue discriminates the two side signs away from the hexagon. -/
noncomputable section
namespace Polygon.Wave.Pole
open Real Filter
open scoped Topology

lemma cos_ne_zero {β M : ℝ} (hm : 1 < M) (h₂ : M ≠ 2) (hβ : β*M = π) : cos β ≠ 0 := by
  have hp : 0 < β := pos_of_mul_pos_left (hβ.symm ▸ pi_pos : 0 < β*M) (by linarith : 0 ≤ M)
  have hlt : β < π := by nlinarith
  intro h
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp h
  have hk₀ : 0 ≤ k := by
    by_contra! hneg
    have h1 : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right h1 pi_pos.le]
  have hk₁ : k ≤ 0 := by
    by_contra! hpos
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [mul_le_mul_of_nonneg_right h1 pi_pos.le]
  have hk' : k = 0 := by omega
  rw [hk', Int.cast_zero] at hk
  apply h₂
  apply mul_left_cancel₀ hp.ne'
  linarith

/-- With opposite signs the angular weight is untranslated. Its difference
denominator at shift one is `-2 cos β`, so there is no simple pole. -/
lemma opposite_step {β A M u : ℝ} (hm : 1 < M) (h₂ : M ≠ 2) (hβ : β*M = π)
    (hg : -cos β - cos (β*(u+(u+1))) ≠ 0) :
    Tendsto (fun t => t * weight β A u (u+1+t)) (𝓝[≠] 0) (𝓝 0) := by
  have hd : -cos β - cos (β*(u-(u+1))) ≠ 0 := by
    rw [show β*(u-(u+1)) = -β by ring, cos_neg]
    exact fun h => cos_ne_zero hm h₂ hβ (by linarith)
  have hc : ContinuousAt (fun t => weight β A u (u+1+t)) 0 := by
    unfold weight
    have h₁ := show -cos β - cos (β*(u-(u+1+(0:ℝ)))) ≠ 0 by simpa using hd
    have h₀ := show -cos β - cos (β*(u+(u+1+(0:ℝ)))) ≠ 0 by simpa using hg
    exact continuousAt_const.mul
      (((by fun_prop : ContinuousAt (fun t => -cos β - cos (β*(u-(u+1+t)))) 0).inv₀ h₁).sub
      ((by fun_prop : ContinuousAt (fun t => -cos β - cos (β*(u+(u+1+t)))) 0).inv₀ h₀))
  have ht := (continuousAt_id.mul hc).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  change Tendsto (fun t => t * weight β A u (u+1+t)) (𝓝[≠] 0)
    (𝓝 ((0:ℝ) * weight β A u (u+1+0))) at ht
  rwa [zero_mul] at ht

/-- The two side blocks and the closing chord have forced signs, up to reflection. -/
theorem closure_signs {n : ℕ} (hn : 5 ≤ n) (i j q : ℤ)
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (hq : q = 2 ∨ q = -2)
    (hc : (n:ℤ) ∣ i+j+q) :
    (i = 1 ∧ j = 1 ∧ q = -2) ∨ (i = -1 ∧ j = -1 ∧ q = 2) := by
  obtain ⟨k,hk⟩ := hc
  have hk₀ : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · exact h
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg n)
      omega
  rw [hk₀, mul_zero] at hk
  omega

end Polygon.Wave.Pole

