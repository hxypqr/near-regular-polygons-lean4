import Polygon.CornerRateKernelIntegrals
import Polygon.CapacityTrials

/-! # Reduction of the row heat equation to smooth tests

Compactly supported smooth tests are dense for the Dirichlet norm.
Green's formula turns their energy pairing against an arbitrary row
into an integral against the classical Laplacian. Local boundedness
of the row energy suffices to pass to the limit in the derivatives. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open Set MeasureTheory Filter Topology Tail.Physical Capacity.Dirichlet
open scoped RealInnerProductSpace

variable {K : Body}

/-- A smooth function supported in the interior, viewed as a Dirichlet vector. -/
def test (u : functions K) : H K :=
  ⟨Capacity.Dirichlet.trial K u,pair_mem _⟩

lemma test_dense (v : H K) :
    ∃ u : ℕ → functions K, Tendsto (fun i => test (u i)) atTop (𝓝 v) := by
  obtain ⟨u,hu⟩ := trial_dense v.val
  exact ⟨u,tendsto_subtype_rng.mpr hu⟩

lemma test_embed (u : functions K) : ⇑(embed K (test u)) =ᵐ[volume] u.val := by
  change ⇑(inclusion K (Capacity.Dirichlet.trial K u)) =ᵐ[volume] u.val
  rw [inclusion_eq _ (trial_pair u)]
  exact (Strict.scalar_mem (smooth_mem u)).coeFn_toLp

lemma test_mass (u : functions K) (w : H K) :
    ⟪embed K (test u),embed K w⟫ = ∫ y, embed K w y * u.val y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [test_embed u] with y hy
  rw [Real.inner_apply,hy,mul_comm]

/-- The negative Laplacian represents the energy pairing in the mass space. -/
lemma test_laplacian (u : functions K) (w : H K) :
    ⟪test u,w⟫ = ⟪-(Strict.pair (Strict.lap_smooth (smooth_mem u))).1,embed K w⟫ := by
  rw [inner_neg_left,real_inner_comm w (test u),real_inner_comm (embed K w)]
  exact Strict.green (K := K) (z := realize K w.val) w.property (smooth_mem u)

lemma test_green (u : functions K) (w : H K) :
    ⟪test u,w⟫ = -∫ y, embed K w y * Strict.lap u.val y := by
  rw [test_laplacian,inner_neg_left,L2.inner_def]
  apply congrArg Neg.neg
  apply integral_congr_ae
  have he : ⇑(Strict.pair (Strict.lap_smooth (smooth_mem u))).1 =ᵐ[volume]
      Strict.lap u.val := (Strict.scalar_mem (Strict.lap_smooth (smooth_mem u))).coeFn_toLp
  filter_upwards [he] with y hy
  rw [Real.inner_apply,hy,mul_comm]

/-- A local bound on the Hilbert norm makes the derivatives converge locally uniformly. -/
private lemma weak_limit (w : ℝ → H K) {u : ℕ → H K} {v : H K}
    (hu : Tendsto u atTop (𝓝 v))
    (hb : ∀ t : ℝ, 0 < t → ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖w s‖ ≤ C)
    (hd : ∀ n, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => ⟪embed K (u n), embed K (w s)⟫) (-⟪u n,w t⟫) t)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ⟪embed K v, embed K (w s)⟫) (-⟪v,w t⟫) t := by
  have hlim : TendstoLocallyUniformlyOn (fun n s => -⟪u n,w s⟫)
      (fun s => -⟪v,w s⟫) atTop (Ioi (0:ℝ)) := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε a ha
    obtain ⟨C,hC⟩ := hb a ha
    refine ⟨{s | ‖w s‖ ≤ C},mem_nhdsWithin_of_mem_nhds hC,?_⟩
    have hu' : Tendsto (fun n => (u n).val.val) atTop (𝓝 v.val.val) :=
      tendsto_subtype_rng.mp (tendsto_subtype_rng.mp hu)
    have h : Tendsto (fun n => ‖v.val.val - (u n).val.val‖ * C) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_mul] using
        ((tendsto_const_nhds (x:=v.val.val)).sub hu').norm.mul_const C
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn s hs
    rw [dist_neg_neg,dist_eq_norm]
    change ‖⟪v.val.val,(w s).val.val⟫ - ⟪(u n).val.val,(w s).val.val⟫‖ < ε
    rw [← inner_sub_left]
    exact (norm_inner_le_norm (𝕜 := ℝ) (v.val.val - (u n).val.val) (w s).val.val).trans_lt
      ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_lt hn)
  refine hasDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun n s => ⟪embed K (u n), embed K (w s)⟫) isOpen_Ioi hlim
    (Eventually.of_forall hd) ?_ ht
  intro s _
  exact (((embed K).continuous.tendsto _).comp hu).inner tendsto_const_nhds

/-- Weak heat equation against every energy vector from the classical compact
test identity. For each given vector only a countable family of tests is used. -/
theorem weakHeat_of_tests (row : ℝ → Plane → H K)
    (hr : ∀ t > 0, ∀ x, killed K t x =ᵐ[volume] ⇑(embed K (row t x)))
    (hb : ∀ᵐ x ∂(volume : Measure Plane), ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖row s x‖ ≤ C)
    (hd : ∀ u : functions K, ∀ᵐ x ∂(volume : Measure Plane), ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => ∫ y, killed K s x y * u.val y)
        (∫ y, killed K t x y * Strict.lap u.val y) t) :
    ∀ v : H K, ∀ᵐ x ∂(volume : Measure Plane), ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => ⟪embed K v, embed K (row s x)⟫) (-⟪v,row t x⟫) t := by
  intro v
  obtain ⟨u,hu⟩ := test_dense v
  filter_upwards [hb,ae_all_iff.mpr (fun i => hd (u i))] with x hx hx'
  refine weak_limit (fun s => row s x) hu hx ?_
  intro i t ht
  rw [test_green,neg_neg]
  have he (s : ℝ) (hs : 0 < s) (f : Plane → ℝ) :
      (∫ y, embed K (row s x) y * f y) = ∫ y, killed K s x y * f y := by
    apply integral_congr_ae
    filter_upwards [hr s hs x] with y hy
    rw [hy]
  rw [he t ht]
  apply (hx' i t ht).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [test_mass,he s hs]

end CornerRate.Kernel
end Polygon
