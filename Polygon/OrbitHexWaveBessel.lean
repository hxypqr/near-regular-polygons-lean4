import Polygon.OrbitHexWaveSchur

/-! Bessel summation identifies the matrix of an integral operator
in two local isometric charts. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory Tail Filter
open scoped InnerProductSpace ComplexConjugate

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {I J : F →ₗᵢ[ℂ] LpSpace μ} {D : Operators F} {K : X → X → ℂ}

lemma row_bessel (I : F →ₗᵢ[ℂ] LpSpace μ) (b : HilbertBasis ℕ ℂ F)
    (g : X → ℂ) (hg : MemLp g 2 μ) (s : Finset ℕ) :
    (∑ i ∈ s, ‖∫ y, g y * I (b i) y ∂μ‖^2) ≤ ∫ y, ‖g y‖^2 ∂μ := by
  have hi : MemLp (fun y => conj (g y)) 2 μ := by
    have hm := Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    simpa only [RCLike.norm_conj] using
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  let w := hi.toLp (fun y => conj (g y))
  have he (i : ℕ) : (∫ y, g y * I (b i) y ∂μ) = ⟪w,I (b i)⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with y hy
    rw [RCLike.inner_apply,show w y = _ from hy]
    simp [mul_comm]
  have hf : Orthonormal ℂ (fun i => I (b i)) :=
    b.orthonormal.comp_linearIsometry I
  have ht : (∫ y, ‖g y‖^2 ∂μ) = ‖w‖^2 := by
    rw [← square_integral]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with y hy
    rw [show w y = _ from hy]
    simp
  rw [ht]
  simp_rw [he,norm_inner_symm w]
  exact hf.sum_inner_products_le w (s:=s)

lemma Realized.hs_bound (hd : Realized I J D K) (b : HilbertBasis ℕ ℂ F)
    (hk : ∀ x, MemLp (K x) 2 μ)
    (hb : Integrable (fun x => ∫ y, ‖K x y‖^2 ∂μ) μ) (s : Finset ℕ) :
    (∑ i ∈ s, ‖D (b i)‖^2) ≤ ∫ x, ∫ y, ‖K x y‖^2 ∂μ ∂μ := by
  have hi (i : ℕ) : Integrable (fun x => ‖J (D (b i)) x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (J (D (b i))))).mp
      (Lp.memLp _)
  have he (i : ℕ) : ‖D (b i)‖^2 = ∫ x, ‖J (D (b i)) x‖^2 ∂μ := by
    rw [square_integral,J.norm_map]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) hb ?_
  filter_upwards [ae_all_iff.mpr (fun i => hd (b i))] with x hx
  simp only [hx]
  exact row_bessel I b (K x) (hk x) s

set_option maxHeartbeats 800000 in
theorem Realized.matrix (hd : Realized I J D K) (b : HilbertBasis ℕ ℂ F)
    (hk : ∀ x, MemLp (K x) 2 μ)
    (hb : Integrable (fun x => ∫ y, ‖K x y‖^2 ∂μ) μ) :
    ∃ A : HS, Entries b D A ∧ ‖A‖^2 ≤ ∫ x, ∫ y, ‖K x y‖^2 ∂μ ∂μ := by
  let entry := fun p : ℕ × ℕ => ⟪b p.1,D (b p.2)⟫_ℂ
  let f := fun p : ℕ × ℕ => ‖entry p.swap‖^2
  have hs := summable_of_sum_le (f:=fun i => ‖D (b i)‖^2)
    (fun _ => sq_nonneg _) (hd.hs_bound b hk hb)
  have he (j : ℕ) : (∑' i, f (j,i)) = ‖D (b j)‖^2 := parseval b (D (b j))
  have hf : Summable f := (summable_prod_of_nonneg (f:=f) (fun _ => sq_nonneg _)).mpr
    ⟨fun j => b.orthonormal.inner_products_summable (D (b j)),by simp only [he]; exact hs⟩
  let A : HS := ⟨entry,hs_mem (f:=entry) hf.prod_symm⟩
  refine ⟨A,fun i j => rfl,?_⟩
  have hswap := (Equiv.prodComm ℕ ℕ).tsum_eq f
  rw [← (hs_hasSum A).tsum_eq]
  refine hswap.le.trans ?_
  rw [hf.tsum_prod]
  simp only [he]
  exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (hd.hs_bound b hk hb)

end Polygon.Hexagon.Packet.Strict
