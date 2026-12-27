import Polygon.OrbitSpatialFamilyDisk

/-! # Uniform rapid error estimates over bounded families of packets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set MeasureTheory Bornology
open scoped SchwartzMap ContDiff
variable {ι : Type}

namespace ProfileDisk
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem rapid_ball (T : ℝ → Set (E →L[ℂ] F)) (q : ℝ)
    (h : ∀ x, ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ L ∈ T t, ‖L x‖ ≤ M*t^q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ L ∈ T t, ∀ x, ‖x‖ = 1 → ‖L x‖ ≤ M*t^q := by
  let A := fun p : ℕ × ℕ => {x : E | ∀ t ∈ Ioo (0:ℝ) (1/(p.1+1:ℝ)), ∀ L ∈ T t,
    ‖L x‖ ≤ (p.2:ℝ)*t^q}
  have hA (p) : IsClosed (A p) := by
    simp only [A,setOf_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_iInter fun L => isClosed_iInter fun _ =>
        isClosed_le L.continuous.norm continuous_const
  have ha : ⋃ p, A p = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨M,hM⟩ := h x
    obtain ⟨b,hb,he⟩ := Metric.mem_nhdsWithin_iff.mp hM
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hb
    obtain ⟨n,hn⟩ := exists_nat_gt M
    refine mem_iUnion.mpr ⟨(k,n),?_⟩
    intro t ht L hL
    have hb' : t ∈ Metric.ball (0:ℝ) b := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans hk
    exact (he ⟨hb',ht.1⟩ L hL).trans (mul_le_mul_of_nonneg_right hn.le (Real.rpow_nonneg ht.1.le _))
  obtain ⟨p,y,hy⟩ := nonempty_interior_of_iUnion_of_closed hA ha
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let a := ε/2
  have he : 0 < a := half_pos hε
  refine ⟨(p.2+p.2:ℝ)/a,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/(p.1+1:ℝ))] with t ht L hL x hx
  have hz : (a:ℂ) • x + y ∈ Metric.ball y ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg he.le,hx,mul_one]
    exact half_lt_self hε
  have hn := (norm_sub_le _ _).trans (add_le_add (hb hz t ht L hL) ((interior_subset hy) t ht L hL))
  rw [map_add,add_sub_cancel_right,map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg he.le] at hn
  rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm,add_mul]
  exact hn

theorem rapid_family (T : ℝ → Set (𝓢(Plane,ℂ) →L[ℂ] F)) (q : ℝ)
    (h : ∀ g, ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ L ∈ T t, ‖L g‖ ≤ M*t^q)
    {V : Set 𝓢(Plane,ℂ)} (hV : IsVonNBounded ℂ V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ L ∈ T t, ∀ g ∈ V, ‖L g‖ ≤ M*t^q := by
  have hv : IsVonNBounded ℂ (range (fun g : V => g.val)) := by
    simpa using hV
  let B := combineCLM hv
  let A := fun t => (fun L : 𝓢(Plane,ℂ) →L[ℂ] F => L.comp B) '' (T t)
  obtain ⟨M,hM,hb⟩ := rapid_ball A q (by
    intro x
    obtain ⟨m,hm⟩ := h (B x)
    refine ⟨m,?_⟩
    filter_upwards [hm] with t ht L hL
    obtain ⟨L',hl,rfl⟩ := hL
    exact ht L' hl)
  refine ⟨M,hM,?_⟩
  filter_upwards [hb] with t ht L hL g hg
  obtain ⟨c,hc,hg'⟩ := lifts hv ⟨g,hg⟩
  have h' := ht (L.comp B) (mem_image_of_mem _ hL) c hc
  change B c = g at hg'
  rwa [ContinuousLinearMap.comp_apply,hg'] at h'

end ProfileDisk
end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
