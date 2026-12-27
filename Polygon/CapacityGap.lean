import Mathlib

/-! Uniform gaps for a complete multiplicity block of an ordered spectrum. -/
noncomputable section
namespace Polygon.Capacity
open Filter Finset
open scoped Topology

structure Spectra (x y : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : Prop where
  xpos : ∀ i j, 0 < x i j
  ypos : ∀ i j, 0 < y i j
  zpos : ∀ j, 0 < z j
  nested : ∀ i j, x i j ≤ y i j
  ymono : ∀ i, Monotone (y i)
  zmono : Monotone z
  xlim : ∀ j, Tendsto (fun i => x i j) atTop (𝓝 (z j))
  ylim : ∀ j, Tendsto (fun i => y i j) atTop (𝓝 (z j))

variable {x y : ℕ → ℕ → ℝ} {z : ℕ → ℝ} {Λ : ℝ} {J : Finset ℕ}

lemma Spectra.bound (S : Spectra x y z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in atTop, ∀ k, 0 ≤ (y i k)⁻¹ ∧ (y i k)⁻¹ ≤ M := by
  have h := (S.ylim 0).inv₀ (S.zpos 0).ne'
  refine ⟨(z 0)⁻¹ + 1, add_nonneg (inv_nonneg.mpr (S.zpos 0).le) zero_le_one, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one _))] with i hi k
  exact ⟨(inv_pos.mpr (S.ypos i k)).le,
    le_trans (inv_anti₀ (S.ypos i 0) (S.ymono i (Nat.zero_le k))) (le_of_lt hi)⟩

/-- Split off all indices up to one past the cluster. Monotonicity treats
the entire remaining tail with the single gap at that index. -/
theorem Spectra.gaps (S : Spectra x y z) (hΛ : 0 < Λ)
    (hJ : ∀ j, j ∈ J ↔ z j = Λ) (hj : ∃ j, z j = Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ j ∈ J,
      δ ≤ ((x i j)⁻¹)^2 ∧ ∀ k, k ∉ J → δ ≤ ((x i j)⁻¹ - (y i k)⁻¹)^2 := by
  obtain ⟨N,hN⟩ := (show ∀ᶠ n in atTop, J ⊆ range n from
    tendsto_finset_range.eventually (eventually_ge_atTop J)).exists
  have hN' : N ∉ J := fun h => (lt_irrefl N) (mem_range.mp (hN h))
  have hlt : Λ < z N := by
    obtain ⟨j,h⟩ := hj
    have hle := S.zmono (mem_range.mp (hN ((hJ j).mpr h))).le
    exact lt_of_le_of_ne (h ▸ hle) (fun he => hN' ((hJ _).mpr he.symm))
  let F := (range (N+1)) \ J
  have hF : N ∈ F := mem_sdiff.mpr ⟨mem_range.mpr (by omega), hN'⟩
  let gap (k : ℕ) := (Λ⁻¹ - (z k)⁻¹)^2
  obtain ⟨k₀,h₀,hmin⟩ := F.exists_min_image gap ⟨N,hF⟩
  have hg : 0 < gap k₀ := by
    apply sq_pos_of_ne_zero
    apply sub_ne_zero.mpr
    intro he
    exact (mem_sdiff.mp h₀).2 ((hJ _).mpr (inv_injective he).symm)
  let δ := min ((Λ⁻¹)^2) (gap k₀) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ < (Λ⁻¹)^2 := (half_lt_self (lt_min (by positivity) hg)).trans_le
    (min_le_left _ _)
  have h₂ (k : ℕ) (hk : k ∈ F) : δ < gap k :=
    (half_lt_self (lt_min (by positivity) hg)).trans_le
      ((min_le_right _ _).trans (hmin k hk))
  refine ⟨δ,hδ,(eventually_all_finset J).mpr ?_⟩
  intro j hj
  have hx : Tendsto (fun i => (x i j)⁻¹) atTop (𝓝 Λ⁻¹) := by
    rw [← (hJ j).mp hj]
    exact (S.xlim j).inv₀ (S.zpos j).ne'
  have hfinite : ∀ᶠ i in atTop, ∀ k ∈ F, δ ≤ ((x i j)⁻¹ - (y i k)⁻¹)^2 := by
    refine (eventually_all_finset F).mpr (fun k hk => ?_)
    exact (((hx.sub ((S.ylim k).inv₀ (S.zpos k).ne')).pow 2).eventually
      (lt_mem_nhds (h₂ k hk))).mono (fun _ h => le_of_lt h)
  have hpos := hx.sub ((S.ylim N).inv₀ (S.zpos N).ne')
  filter_upwards [hfinite,(hx.pow 2).eventually (lt_mem_nhds h₁),
    hpos.eventually (lt_mem_nhds (sub_pos.mpr (inv_strictAnti₀ hΛ hlt)))] with i hi h₃ h₄
  refine ⟨le_of_lt h₃, fun k hk => ?_⟩
  by_cases h : k ≤ N
  · exact hi k (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hk⟩)
  · exact (hi N hF).trans (pow_le_pow_left₀ (le_of_lt h₄)
      (sub_le_sub_left (inv_anti₀ (S.ypos i N) (S.ymono i (le_of_not_ge h))) _) 2)

end Polygon.Capacity

