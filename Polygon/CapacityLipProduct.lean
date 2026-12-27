import Polygon.CapacityMollify
import Polygon.CapacityProductEstimate
import Polygon.CapacityDistanceLimit

/-! A Lipschitz multiplier on the ambient body preserves H¹₀. The
derivative estimate is obtained by weak lower semicontinuity. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter MeasureTheory Set Topology Metric
open scoped NNReal

attribute [local instance] separable

variable {A : Body} [CompactSpace A.pts] (D : Factory A) {t : C(A.pts,ℝ)} {L : ℝ≥0}

include D in
lemma extend_lip (ht : LipschitzWith L t) :
    ∃ g : Plane → ℝ, LipschitzWith L g ∧ ∀ x : A.pts, g x = t x := by
  have he : LipschitzOnWith L (t ∘ D.e) A.pts := by
    intro x hx y hy
    rw [Function.comp_apply,Function.comp_apply,show D.e x = ⟨x,hx⟩ from D.fixed ⟨x,hx⟩,
      show D.e y = ⟨y,hy⟩ from D.fixed ⟨y,hy⟩]
    exact ht ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨g,hg,h⟩ := he.extend_real
  exact ⟨g,hg,fun x => (h x.property).symm.trans (congrArg t (D.fixed x))⟩

lemma scalar_limit {f : Plane → ℝ} {g : ℕ → Plane → ℝ} {v : ℕ → space A}
    {φ : ℕ → ℕ} {z w : space A} (he : ∀ x : A.pts, f x = t x)
    (hg : ∀ i x, dist (g i x) (f x) ≤ L * step i)
    (hv : ∀ i, ∀ᵐ x ∂volume, inclusion A (v i) x = g i x * inclusion A w x)
    (hφ : StrictMono φ)
    (hs : Tendsto (fun i => inclusion A (v (φ i))) atTop (𝓝 (inclusion A z))) :
    ∀ᵐ x ∂volume, inclusion A z x = t (D.e x) * inclusion A w x := by
  obtain ⟨ψ,hψ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hv,hp,Strict.vanish (pair_mem w)] with x hx hy hw
  have hg' : Tendsto (fun i => g i x) atTop (𝓝 (f x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun i => dist_nonneg) (fun i => hg i x)
    simpa using step_lim.const_mul (L : ℝ)
  have he' : t (D.e x) * inclusion A w x = f x * inclusion A w x := by
    by_cases h : x ∈ interior A.pts
    · rw [show D.e x = ⟨x,interior_subset h⟩ from D.fixed ⟨x,interior_subset h⟩,
        ← he ⟨x,interior_subset h⟩]
    rw [show inclusion A w x = 0 from hw h,mul_zero,mul_zero]
  rw [he']
  apply tendsto_nhds_unique hy
  exact ((hg'.mul_const _).comp (hφ.comp hψ).tendsto_atTop).congr'
    (Eventually.of_forall fun i => (hx _).symm)
    
theorem lip_product (ht : LipschitzWith L t) (w : space A) :
    ∃ v : space A, (∀ᵐ x ∂volume, inclusion A v x = t (D.e x) * inclusion A w x) ∧
      ‖v.val - D.T t w.val‖ ≤ L * ‖inclusion A w‖ := by
  obtain ⟨f,hf,he⟩ := extend_lip D ht
  choose g hc hl hg using fun i => mollify hf (step_pos i)
  have h (i : ℕ) (x : A.pts) : dist (g i x) (t x) ≤ L * step i := by
    rw [← he]; exact hg i x
  choose v hv hd using fun i => product_estimate D (hc i) (hl i) (h i) w
  have ht' : Tendsto (fun i => L * step i * ‖w‖ + L * ‖inclusion A w‖) atTop
      (𝓝 (L * ‖inclusion A w‖)) := by
    simpa using ((step_lim.const_mul (L : ℝ)).mul_const ‖w‖).add_const (L * ‖inclusion A w‖)
  obtain ⟨C,hC⟩ := ht'.bddAbove_range
  have hb (i) : ‖v i‖ ≤ C + ‖D.T t w.val‖ := by
    have h₁ : ‖(v i).val - D.T t w.val‖ ≤ C := (hd i).trans (hC (mem_range_self i))
    exact (norm_le_norm_sub_add (v i).val (D.T t w.val)).trans (add_le_add_left h₁ _)
  obtain ⟨φ,z,hφ,hz,hs⟩ := compact_subseq (compact A) v hb
  refine ⟨z,?_,distance_limit (space A).subtypeL (D.T t w.val) hz (fun i => hd (φ i))
    (ht'.comp hφ.tendsto_atTop)⟩
  exact scalar_limit D he hg hv hφ hs

end Polygon.Capacity.Dirichlet
