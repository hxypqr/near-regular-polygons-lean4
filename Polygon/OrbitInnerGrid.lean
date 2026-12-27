import Polygon.OrbitBandSpecialize

/-! # Simultaneous inner specialization from a product of integer tails -/
noncomputable section
namespace Polygon.Transfer
open Filter Topology Set OrbitMark
variable {n d : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

theorem BandProof.integers {f : ℝ → space n → ℝ} {u : ℝ}
    (hd : ∀ y, Grid.Degree d (f y)) (hc : ClearAt u f)
    (hw : ∀ᶠ b : ℕ in atTop, BandProof hn hR d (f (b:ℝ)⁻¹)) :
    BandProof hn hR d (f u) := by
  obtain ⟨q,hq,hu,hg⟩ := hc
  apply BandProof.cancel hu
  let B := {y | BandProof hn hR d (f y)}
  refine BandProof.extend (B := B) (f := fun y => q y • f y)
    (z := 0) isPreconnected_univ (mem_univ _) (mem_univ _)
    (fun t _ => .scale _ (hd t)) hg ?_ (fun t h => .scale _ h)
  have ht : Tendsto (fun b : ℕ => (b:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with b hb
    exact inv_ne_zero (by positivity)
  exact ht.frequently (hw.frequently.mono fun b hb => ⟨hb,mem_univ _⟩)

theorem BandProof.inner_grid {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → space n → ℝ) (B : ℕ)
    (hd : ∀ y, Grid.Degree d (f y))
    (hc : ∀ (i : ι) (y : ι → ℝ), y i ≠ 0 →
      ClearAt (y i) (fun t => f (Function.update y i t)))
    (hw : ∀ y, (∀ i, ∃ b : ℕ, B ≤ b ∧ y i = (b:ℝ)⁻¹) → BandProof hn hR d (f y))
    (y : ι → ℝ) (hy : ∀ i, y i ≠ 0) :
    BandProof hn hR d (f y) := by
  suffices aux : ∀ S : Finset ι, ∀ y : ι → ℝ, (∀ i ∈ S, y i ≠ 0) →
      (∀ i ∉ S, ∃ b : ℕ, B ≤ b ∧ y i = (b:ℝ)⁻¹) → BandProof hn hR d (f y) from
    aux Finset.univ y (fun i _ => hy i) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun y _ h => hw y fun i => h i (Finset.notMem_empty i)
  | @insert i T hi ih =>
    intro x hx h
    have hc' := hc i x (hx i (by simp))
    suffices BandProof hn hR d (f (Function.update x i (x i))) by simpa
    apply BandProof.integers (f := fun t => f (Function.update x i t)) (fun t => hd _) hc'
    filter_upwards [eventually_ge_atTop B] with b hb
    apply ih
    · intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
      exact hx j (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases he : j = i
      · subst j; exact ⟨b,hb,by simp⟩
      · rw [Function.update_of_ne he]
        exact h j (by simp [he,hj])

end Polygon.Transfer

