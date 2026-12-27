import Polygon.CapacitySupported
import Polygon.TailPhysicalSpace

/-! A uniform energy bound for approximants in one fixed ambient domain
passes to a Dirichlet vector on any convex body supporting the limit. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
open Capacity.Dirichlet
attribute [local instance] Capacity.Dirichlet.separable

private lemma limit_energy_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : V} {w : ℕ → V} {C : ℝ} (hb : ∀ i, ‖w i‖ ≤ C)
    (hl : Tendsto (fun i => ⟪w i, v⟫) atTop (𝓝 ⟪v, v⟫)) : ‖v‖ ≤ C := by
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · rw [← hv]
    exact (norm_nonneg _).trans (hb 0)
  apply le_of_mul_le_mul_right _ hv
  rw [← real_inner_self_eq_norm_mul_norm]
  exact le_of_tendsto hl (Eventually.of_forall fun i =>
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb i) hv.le))

lemma energy_of_ambient_limit (K : Body) (f : Plane → ℝ) (hf : ∀ x, x ∉ K.pts → f x = 0)
    (g : ℕ → Plane → ℝ) (hg : ∀ i, Trials.Smooth (g i))
    (A : Body) (hA : K.pts ⊆ A.pts) (hs : ∀ i, tsupport (g i) ⊆ interior A.pts)
    {C : ℝ} (hb : ∀ i, ‖(Strict.pair (hg i)).2‖ ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    ∃ w : Tail.Physical.H K, f =ᵐ[volume] ⇑(Tail.Physical.embed K w) ∧ ‖w‖ ≤ C := by
  let u : ℕ → functions A := fun i => ⟨g i, hg i, hs i⟩
  let w := fun i => trial A (u i)
  have hw (i : ℕ) : ‖w i‖ ≤ C := hb i
  obtain ⟨φ, v, hφ, hv, ht⟩ := Capacity.compact_subseq (compact A) w hw
  have hn : ‖v‖ ≤ C := limit_energy_bound (w := w ∘ φ) (fun i => hw _) (hv v)
  obtain ⟨ψ, hψ, hp⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he : f =ᵐ[volume] ⇑(inclusion A v) := by
    filter_upwards [hl, hp, ae_all_iff.mpr (fun i => trial_ae (u i))] with x hx hy hz
    apply tendsto_nhds_unique _ hy
    apply (hx.comp (hφ.comp hψ).tendsto_atTop).congr'
    exact Eventually.of_forall fun i => (hz (φ (ψ i))).symm
  have hvK : (inclusion A v, v.val) ∈ Strict.H0 K := by
    apply supported hA v
    filter_upwards [he] with x hx
    exact fun h => hx.symm.trans (hf x h)
  let z : space K := ⟨v.val, inclusion A v, hvK⟩
  refine ⟨⟨z, pair_mem z⟩, ?_, hn⟩
  change f =ᵐ[volume] ⇑(inclusion K z)
  rw [inclusion_eq z (u := inclusion A v) hvK]
  exact he

/-- A single ball encloses the given thickening and the original body. -/
lemma energy_ball (K : Body) (δ : ℝ) :
    ∃ (A : Body) (r : ℝ), A.pts = closedBall 0 r ∧ K.pts ⊆ A.pts ∧
      cthickening δ K.pts ⊆ interior A.pts := by
  obtain ⟨r, hr⟩ := (K.compact.cthickening (r := δ)).isBounded.subset_ball 0
  have hi := hr.trans ball_subset_interior_closedBall
  have he := (self_subset_cthickening K.pts).trans hi
  let A : Body := ⟨closedBall 0 r, isCompact_closedBall _ _, convex_closedBall _ _,
    K.nonempty.mono he⟩
  exact ⟨A, r, rfl, he.trans interior_subset, hi⟩

/-- Smooth approximations may cross the boundary. Only the limit
needs to vanish outside the body. -/
theorem energy_of_smooth_limit (K : Body) (f : Plane → ℝ) (hf : ∀ x, x ∉ K.pts → f x = 0)
    (g : ℕ → Plane → ℝ) (hg : ∀ i, Trials.Smooth (g i))
    (hs : ∀ i, tsupport (g i) ⊆ cthickening 1 K.pts)
    {C : ℝ} (hb : ∀ i, ‖(Strict.pair (hg i)).2‖ ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    ∃ w : Tail.Physical.H K, f =ᵐ[volume] ⇑(Tail.Physical.embed K w) ∧ ‖w‖ ≤ C := by
  obtain ⟨A, _, _, hA, hi⟩ := energy_ball K 1
  exact energy_of_ambient_limit K f hf g hg A hA (fun i => (hs i).trans hi) hb hl

end Polygon.CornerRate.Kernel
