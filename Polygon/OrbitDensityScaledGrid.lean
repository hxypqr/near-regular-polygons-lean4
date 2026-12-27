import Polygon.OrbitDensityScaledPrefix

/-! # Inner continuation on the reciprocal grid

The continuation of OrbitInnerGrid and OrbitInnerVary takes place in Process. -/
noncomputable section
namespace Polygon.Transfer
open Filter Topology Set OrbitMark
variable {n d : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

theorem Process.integers {f : ℝ → space n → ℝ} {u : ℝ}
    (hd : ∀ y, Grid.Degree d (f y)) (hc : ClearAt u f)
    (hw : ∀ᶠ b : ℕ in atTop, Process hn hR d (f (b:ℝ)⁻¹)) :
    Process hn hR d (f u) := by
  obtain ⟨q,hq,hu,hg⟩ := hc
  apply Process.cancel hu
  let B := {y | Process hn hR d (f y)}
  refine Process.extend (B := B) (f := fun y => q y • f y)
    (z := 0) isPreconnected_univ (mem_univ _) (mem_univ _)
    (fun t _ => .scale _ (hd t)) hg ?_ (fun t h => .scale _ h)
  have ht : Tendsto (fun b : ℕ => (b:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with b hb
    exact inv_ne_zero (by positivity)
  exact ht.frequently (hw.frequently.mono fun b hb => ⟨hb,mem_univ _⟩)

theorem Process.inner_grid {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → space n → ℝ) (B : ℕ)
    (hd : ∀ y, Grid.Degree d (f y))
    (hc : ∀ (i : ι) (y : ι → ℝ), y i ≠ 0 →
      ClearAt (y i) (fun t => f (Function.update y i t)))
    (hw : ∀ y, (∀ i, ∃ b : ℕ, B ≤ b ∧ y i = (b:ℝ)⁻¹) → Process hn hR d (f y))
    (y : ι → ℝ) (hy : ∀ i, y i ≠ 0) :
    Process hn hR d (f y) := by
  suffices aux : ∀ S : Finset ι, ∀ y : ι → ℝ, (∀ i ∈ S, y i ≠ 0) →
      (∀ i ∉ S, ∃ b : ℕ, B ≤ b ∧ y i = (b:ℝ)⁻¹) → Process hn hR d (f y) from
    aux Finset.univ y (fun i _ => hy i) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun y _ h => hw y fun i => h i (Finset.notMem_empty i)
  | @insert i T hi ih =>
    intro x hx h
    have hc' := hc i x (hx i (by simp))
    suffices Process hn hR d (f (Function.update x i (x i))) by simpa
    apply Process.integers (f := fun t => f (Function.update x i t)) (fun t => hd _) hc'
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

namespace Polygon.Transfer.Shear
open Module OrbitMark OrbitMark.Closing Wave Set Filter Topology
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F G : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}

namespace Order
variable (O : Order n r (Fin m))

omit [NeZero r] in
theorem continue_scaled_inner (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m))
    (w : Fin k → ℝ) (p : Fin m → ℝ) (B : ℕ)
    (hw : ∀ y : Fin m → ℝ, (∀ i, ∃ b : ℕ, B ≤ b ∧ y i = (b:ℝ)⁻¹) →
      ∃ G : Fin m → Label n A, (∀ i, (F i).MatchesAt (G i) (y i)) ∧
        Process hn hR d (moment w (fun i => (D i).covector G p) d))
    (y : Fin m → ℝ) (hy : ∀ i, y i ≠ 0) :
    Process hn hR d (moment w (fun i => (D i).varied F p y) d) := by
  refine Process.inner_grid (fun y => moment w (fun i => (D i).varied F p y) d)
    B (fun _ => moment_degree _ _ _) ?_ ?_ y hy
  · intro i z hz
    exact ClearAt.sum Finset.univ
      (f := fun j t x => w j * ((D j).varied F p (Function.update z i t) x)^d)
      fun j _ => (ClearAt.const _).mul (((D j).varied_clear F p z i hz).pow d)
  · intro z h
    obtain ⟨G,hg,ht⟩ := hw z h
    have he : (fun i => (D i).varied F p z) = fun i => (D i).covector G p :=
      funext fun i => (D i).match_varied hg p
    rwa [he]

end Order
end Polygon.Transfer.Shear
