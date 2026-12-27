import Polygon.CornerRateArc

/-! Sector areas for arbitrary gap lengths and positive support data. -/

noncomputable section
namespace Polygon.CornerRate.Cyclic
open Set Real MeasureTheory Filter Tangential

variable {n : ℕ} {θ δ : Fin n → ℝ} {h : ℝ → ℝ} {H : Set Plane}

def score (θ : Fin n → ℝ) (h : ℝ → ℝ) (i : Fin n) := (h (θ i))⁻¹ • face (θ i)

lemma score_def (θ : Fin n → ℝ) (h : ℝ → ℝ) (i : Fin n) (x : Plane) :
    score θ h i x = face (θ i) x / h (θ i) := by
  simp [score,div_eq_mul_inv,mul_comm]

def sector (θ : Fin n → ℝ) (h : ℝ → ℝ) (i : Fin n) : Set Plane :=
  {x | score θ h i x ∈ Ioc 0 1 ∧ ∀ j : Fin n, score θ h j x ≤ score θ h i x}

variable (F : Cyclic θ δ)
include F

lemma score_inj (hp : ∀ i : Fin n, 0 < h (θ i)) :
    Function.Injective (fun i : Fin n => score θ h i) := by
  intro i j hij
  have h₁ := LinearMap.congr_fun hij (ray 1 (θ i))
  have h₂ := LinearMap.congr_fun hij (ray 1 (θ j))
  rw [score_def,score_def,Tangential.eval,Tangential.eval,
    sub_self,cos_zero,one_mul,one_mul,div_eq_div_iff (hp i).ne' (hp j).ne',one_mul,
    show cos (θ j - θ i) = cos (θ i - θ j) by rw [← neg_sub,cos_neg]] at h₁
  rw [score_def,score_def,Tangential.eval,Tangential.eval,
    sub_self,cos_zero,one_mul,one_mul,div_eq_div_iff (hp i).ne' (hp j).ne',one_mul] at h₂
  have he : cos (θ i - θ j) = 1 := by
    apply mul_right_cancel₀ (add_pos (hp i) (hp j)).ne'
    linarith only [h₁,h₂]
  exact Classical.byContradiction fun h => F.separated h he

lemma sector_aeDisjoint (hp : ∀ i : Fin n, 0 < h (θ i))
    {i j : Fin n} (hij : i ≠ j) : AEDisjoint volume (sector θ h i) (sector θ h j) := by
  have hne : score θ h i - score θ h j ≠ 0 := sub_ne_zero.mpr ((score_inj F hp).ne hij)
  apply measure_mono_null _ (Measure.addHaar_submodule volume
    (LinearMap.ker (score θ h i - score θ h j)) (mt LinearMap.ker_eq_top.mp hne))
  intro x hx
  rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply]
  exact sub_eq_zero.mpr (le_antisymm (hx.2.2 i) (hx.1.2 j))

lemma sector_cover (hp : ∀ i : Fin n, 0 < h (θ i)) :
    {y | ∀ i, face (θ i) y ≤ h (θ i)} =ᵐ[volume] ⋃ i : Fin n, sector θ h i := by
  have hne : ∀ᵐ x : Plane ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  apply propext
  change x ∈ {y | ∀ i, face (θ i) y ≤ h (θ i)} ↔ x ∈ ⋃ i : Fin n, sector θ h i
  rw [mem_iUnion]
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := F.positive hx
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => score θ h i x)
      ⟨j,Finset.mem_univ _⟩
    refine ⟨i,⟨?_,?_⟩,fun k => hi k (Finset.mem_univ _)⟩
    · refine lt_of_lt_of_le ?_ (hi j (Finset.mem_univ _))
      rw [score_def]
      exact div_pos hj (hp j)
    · rw [score_def,div_le_one (hp i)]
      exact hm i
  · rintro ⟨i,hx⟩ j
    have hj := (hx.2 j).trans hx.1.2
    rwa [score_def,div_le_one (hp j)] at hj

theorem sector_eq (hc : IsCompact H) (hne : H.Nonempty) (hp : ∀ i : Fin n, 0 < support H (θ i)) (i : Fin n) :
    sector θ (support H) i = coords (θ i) ⁻¹' wedge (support H (θ i)) (F.left H i) (right θ δ H i) := by
  ext x
  let p := score θ (support H) i x
  have ep : p = face (θ i) x / support H (θ i) := score_def _ _ _ _
  have hi : p ∈ Ioc 0 1 ↔ face (θ i) x ∈ Ioc 0 (support H (θ i)) := by
    rw [ep,mem_Ioc,mem_Ioc,div_le_one (hp i),lt_div_iff₀ (hp i),zero_mul]
  change (p ∈ Ioc 0 1 ∧ ∀ j : Fin n, score θ (support H) j x ≤ p) ↔
    (face (θ i) x ∈ Ioc 0 (support H (θ i)) ∧
      tangent (θ i) x ∈ Icc (face (θ i) x / support H (θ i) * (-F.left H i))
        (face (θ i) x / support H (θ i) * right θ δ H i))
  rw [← hi,← ep]
  apply and_congr_right
  intro hx
  have hp' : 0 < p := hx.1
  have he : face (θ i) (p⁻¹ • x) = support H (θ i) := by
    rw [map_smul,smul_eq_mul]
    apply mul_left_cancel₀ hp'.ne'
    rw [← mul_assoc,mul_inv_cancel₀ hp'.ne',one_mul,ep,div_mul_cancel₀ _ (hp i).ne']
  have hs : (∀ j : Fin n, score θ (support H) j x ≤ p) ↔ p⁻¹ • x ∈ fanOuter θ H := by
    change _ ↔ ∀ j : Fin n, face (θ j) (p⁻¹ • x) ≤ support H (θ j)
    apply forall_congr'
    intro j
    rw [score_def,div_le_iff₀ (hp j),map_smul,smul_eq_mul,inv_mul_le_iff₀ hp']
  rw [hs,F.face_bounds hc hne i _ he,map_smul,smul_eq_mul,mem_Icc,mem_Icc,
    le_inv_mul_iff₀ hp',inv_mul_le_iff₀ hp']

theorem area_positive (hc : IsCompact H) (hne : H.Nonempty) (hp : ∀ i : Fin n, 0 < support H (θ i)) :
    volume (fanOuter θ H) ≠ ⊤ ∧
    volume.real (fanOuter θ H) = ∑ i : Fin n, support H (θ i) * (F.left H i + right θ δ H i) / 2 := by
  have hm (i : Fin n) : MeasurableSet (sector θ (support H) i) := by
    rw [sector_eq F hc hne hp]
    exact (coords_volume _).measurable (wedge_measurable _ _ _)
  have hv (i : Fin n) :
      volume (sector θ (support H) i) = ENNReal.ofReal (support H (θ i) * (F.left H i + right θ δ H i) / 2) := by
    have hw' := F.length_nonneg hc hne i
    rw [sector_eq F hc hne hp,(coords_volume _).measure_preimage
      (wedge_measurable _ _ _).nullMeasurableSet,wedge_volume (hp i) hw']
  have hf : Pairwise (Function.onFun (AEDisjoint volume) (fun i : Fin n => sector θ (support H) i)) :=
    fun _ _ hij => sector_aeDisjoint F hp hij
  have hs : volume (fanOuter θ H) = ∑ i : Fin n, volume (sector θ (support H) i) := by
    have he : fanOuter θ H =ᵐ[volume] ⋃ i : Fin n, sector θ (support H) i := sector_cover F hp
    rw [measure_congr he,measure_iUnion₀ hf (fun i => (hm i).nullMeasurableSet),tsum_fintype]
  have hne' (i : Fin n) (_ : i ∈ Finset.univ) :
      volume (sector θ (support H) i) ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
  constructor
  · rw [hs]
    exact ENNReal.sum_ne_top.mpr hne'
  rw [Measure.real_def,hs,ENNReal.toReal_sum hne']
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hv,ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hp i).le (F.length_nonneg hc hne i)) (by norm_num))]

/-- The signed contributions of two neighbouring sides combine into
the single angular quadratic used by the probabilistic argument. -/
theorem area_fan (hc : IsCompact H) (hne : H.Nonempty)
    (hp : ∀ i, 0 < support H (θ i)) : volume.real (fanOuter θ H) = fanSum θ δ H := by
  have reindex : (∑ i, support H (θ i) * F.left H i / 2) =
      ∑ i, support H (θ (F.next i)) * F.left H (F.next i) / 2 :=
    (Equiv.sum_comp F.next (fun i => support H (θ i) * F.left H i / 2)).symm
  rw [(F.area_positive hc hne hp).2]
  simp_rw [mul_add,add_div]
  rw [Finset.sum_add_distrib,reindex,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [left,right,edgeOffset,edgeOffset,F.behind H,Equiv.symm_apply_apply,gapSample,
    F.ahead H,gapArea]
  ring

end Polygon.CornerRate.Cyclic
