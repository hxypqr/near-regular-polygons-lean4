import Polygon.AngleConvex

/-!
# Weighted angle rigidity

For the probability law of a uniformly chosen direction, the variable
`X` records the angle ratio π/(π − δ), allowing X = 1 outside the gaps.
The mixed area inequality and the erosion estimate constrain this law
from opposite sides. Their equality cases recover the regular angle.
-/

noncomputable section
namespace Polygon.Angles
open MeasureTheory Real Set Filter

lemma target_gt_one {n : ℕ} (hn : 3 ≤ n) : 1 < target n := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold target
  exact (one_lt_div (by linarith : 0 < (n:ℝ)-2)).mpr (by linarith)

lemma target_angle {n : ℕ} (hn : 3 ≤ n) : 1-1/target n = 2/(n:ℝ) := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h' : 0 < (n:ℝ)-2 := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  unfold target
  field_simp
  ring

theorem G_target {n : ℕ} (hn : 3 ≤ n) :
    2 * G (target n) = (n:ℝ) * Real.tan (π/n) := by
  rw [G_tan (target_gt_one hn), theta, target_angle hn]
  rw [show π/2 * (2/(n:ℝ)) = π/n by ring, div_div_eq_mul_div]
  ring

lemma measurable_G : Measurable G := by
  unfold G
  apply Measurable.ite (measurableSet_singleton (1:ℝ)) measurable_const
  simp only [Real.cot_eq_cos_div_sin]
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {n : ℕ}

lemma integrable_G (hx : ∀ᵐ ω ∂μ, 1 ≤ X ω) (hi : Integrable X μ) :
    Integrable (G ∘ X) μ := by
  refine ((hi.add (integrable_const (2:ℝ))).const_mul (2/π)).mono'
    ((measurable_G.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [hx] with ω hw
  change ‖G (X ω)‖ ≤ (2/π) * (X ω+2)
  rw [Real.norm_of_nonneg (G_pos hw).le]
  exact G_upper hw

/-- The scalar core of the limit argument. Neither discreteness of the
law nor integrability of `G ∘ X` is needed as an assumption. -/
theorem rigidity (hn : 3 ≤ n) (hx : ∀ᵐ ω ∂μ, 1 ≤ X ω) (hi : Integrable X μ)
    (hmean : target n ≤ ∫ ω, X ω ∂μ) {W : ℝ}
    (hformula : W = 2 * ∫ ω, G (X ω) ∂μ)
    (hbound : W ≤ (n:ℝ) * Real.tan (π/n)) :
    W = (n:ℝ) * Real.tan (π/n) ∧ X =ᵐ[μ] (fun _ => target n) := by
  have hgi := integrable_G hx hi
  have hmem : ∀ᵐ ω ∂μ, X ω ∈ Ici (1:ℝ) := hx
  have hj := strictConvexOn_G.convexOn.map_integral_le continuousOn_G isClosed_Ici hmem hi hgi
  have ht := target_gt_one hn
  have htm := mem_Ici.mpr ht.le
  have hmm := mem_Ici.mpr (ht.le.trans hmean)
  have hG := strictMonoOn_G.monotoneOn htm hmm hmean
  have htG := G_target hn
  have hmean' := strictMonoOn_G.injOn hmm htm (by linarith : G (∫ ω, X ω ∂μ) = G (target n))
  refine ⟨by linarith, ?_⟩
  have hj' := strictConvexOn_G.ae_eq_const_or_map_average_lt
    continuousOn_G isClosed_Ici hmem hi hgi
  simp only [average_eq_integral] at hj'
  rcases hj' with h|h
  · rw [hmean'] at h
    exact h
  linarith

/-- The bridge identity converts the limiting heat inequality to the
mean bound required by `rigidity`. -/
lemma mean_of_bridge (hi : Integrable X μ) {B : ℝ}
    (hbridge : B = (2*π/12) * ∫ ω, X ω + 1 ∂μ)
    (hheat : 2*π * ((target n+1)/12) ≤ B) :
    target n ≤ ∫ ω, X ω ∂μ := by
  rw [integral_add hi (integrable_const (1:ℝ)),integral_const] at hbridge
  simp only [probReal_univ,one_smul] at hbridge
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  linarith

/-- Mixed-area version, with `A` the area of the limit body, `L` its
perimeter, `V` the mixed area, and `W` the comparison body's area. -/
theorem mixed_rigidity (hn : 3 ≤ n) (hx : ∀ᵐ ω ∂μ, 1 ≤ X ω) (hi : Integrable X μ)
    (hmean : target n ≤ ∫ ω, X ω ∂μ) {A L V W : ℝ}
    (hformula : W = 2 * ∫ ω, G (X ω) ∂μ)
    (hA : 0 < A) (hmixed : A*W ≤ V^2) (hper : 2*V = L)
    (hiso : L^2 / (4*A) = (n:ℝ) * Real.tan (π/n)) :
    W = (n:ℝ) * Real.tan (π/n) ∧ V^2 = A*W ∧ X =ᵐ[μ] (fun _ => target n) := by
  rw [← hper, div_eq_iff (by positivity : 4*A ≠ 0)] at hiso
  have hb : W ≤ (n:ℝ) * Real.tan (π/n) := by
    apply (mul_le_mul_iff_right₀ hA).mp
    linarith
  obtain ⟨hw,hx'⟩ := rigidity hn hx hi hmean hformula hb
  exact ⟨hw, by rw [hw]; linarith, hx'⟩

/-- Angle ratio attached to a complementary gap, with δ = 0 encoding
the part of the circle covered by the support of the normals. -/
def ratio (δ : ℝ) : ℝ := (1-δ/π)⁻¹

lemma ratio_gt_one {δ : ℝ} (hd : 0 < δ) (hu : δ < π) : 1 < ratio δ := by
  have hp : 0 < 1-δ/π := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr hu)
  exact (one_lt_inv₀ hp).mpr (sub_lt_self _ (by positivity))

lemma angle_of_ratio (δ : ℝ) : 1-1/ratio δ = δ/π := by
  simp [ratio]

theorem gap_of_target {δ : ℝ} (hn : 3 ≤ n) (he : ratio δ = target n) :
    δ = 2*π/(n:ℝ) := by
  have h := target_angle hn
  rw [← he] at h
  simp only [ratio, one_div, inv_inv, sub_sub_cancel] at h
  rw [div_eq_iff Real.pi_ne_zero] at h
  rw [h]
  ring

/-- Contribution of one gap to the normalized heat coefficient. -/
lemma gap_heat {δ : ℝ} (hu : δ < π) :
    δ/(2*π) * (ratio δ+1) = (ratio δ - 1/ratio δ)/2 := by
  have hp : 0 < 1-δ/π := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr hu)
  rw [show δ/(2*π) = (1-1/ratio δ)/2 by rw [angle_of_ratio]; ring]
  have hr : 0 < ratio δ := inv_pos.mpr hp
  field_simp
  ring

/-- Contribution of one gap to the disk area. -/
lemma gap_disk {δ : ℝ} (hd : 0 < δ) (hu : δ < π) :
    2 * (δ/(2*π)) * G (ratio δ) = Real.tan (δ/2) := by
  rw [G_tan (ratio_gt_one hd hu),theta,angle_of_ratio]
  rw [show π/2 * (δ/π) = δ/2 by field_simp]
  field_simp

private lemma count_equal_events {ι : Type*} {E : ι → Set Ω}
    (hn : 0 < n) (hm : ∀ i, MeasurableSet (E i))
    (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hw : ∀ i, μ.real (E i) = 1/(n:ℝ))
    (hfull : (⋃ i, E i) =ᵐ[μ] univ) :
    Finite ι ∧ Nat.card ι = n := by
  classical
  have hnp : 0 < (n:ℝ) := by positivity
  have hsum (s : Finset ι) : μ.real (⋃ i ∈ s, E i) = (s.card:ℝ)/(n:ℝ) := by
    have hd' : (s:Set ι).PairwiseDisjoint E := fun i _ j _ hij => hd i j hij
    rw [measureReal_biUnion_finset hd' (fun i _ => hm i)]
    simp [hw, div_eq_mul_inv]
  have hfin : Finite ι := by
    by_contra! h
    let s := (Finset.range (n+1)).map (Infinite.natEmbedding ι)
    have h₁ := measureReal_mono (μ:=μ) (subset_univ (⋃ i ∈ s, E i))
    rw [hsum s,probReal_univ,div_le_one hnp] at h₁
    have h₂ : s.card ≤ n := by exact_mod_cast h₁
    simp [s] at h₂
  letI := Fintype.ofFinite ι
  refine ⟨hfin, ?_⟩
  have hh := hsum Finset.univ
  simp only [Finset.mem_univ, iUnion_true, Finset.card_univ] at hh
  rw [measureReal_congr hfull,probReal_univ,eq_div_iff hnp.ne',one_mul] at hh
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hh.symm

/-- The law can be represented by any family of disjoint measurable
gap events. The conclusion rules out a residual continuous part, counts
the complementary gaps, and determines their common length. -/
theorem regular_gaps {ι : Type*} {E : ι → Set Ω} {δ : ι → ℝ}
    (hn : 3 ≤ n) (hδ : ∀ i, 0 < δ i) (hm : ∀ i, MeasurableSet (E i))
    (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hw : ∀ i, μ.real (E i) = δ i/(2*π))
    (hgap : ∀ i, ∀ᵐ ω ∂μ, ω ∈ E i → X ω = ratio (δ i))
    (hrest : ∀ᵐ ω ∂μ, ω ∉ ⋃ i, E i → X ω = 1)
    (hX : X =ᵐ[μ] fun _ => target n) :
    (∀ i, δ i = 2*π/n) ∧ (⋃ i, E i) =ᵐ[μ] univ ∧ Finite ι ∧ Nat.card ι = n := by
  have hlen : ∀ i, δ i = 2*π/n := by
    intro i
    apply gap_of_target hn
    by_contra hne
    have hs : ∀ᵐ ω ∂μ, ω ∉ E i := by
      filter_upwards [hgap i,hX] with ω h₁ h₂ hω
      exact hne ((h₁ hω).symm.trans h₂)
    have hzero : μ (E i) = 0 := by simpa using ae_iff.mp hs
    have hp : 0 < μ.real (E i) := by rw [hw]; exact div_pos (hδ i) (by positivity)
    exact ((measureReal_ne_zero_iff).mp hp.ne') hzero
  have hfull : (⋃ i, E i) =ᵐ[μ] univ := by
    filter_upwards [hrest,hX] with ω h₁ h₂
    exact propext ⟨fun _ => trivial,fun _ => Classical.byContradiction fun h =>
      (target_gt_one hn).ne ((h₁ h).symm.trans h₂)⟩
  have hprob : ∀ i, μ.real (E i) = 1/(n:ℝ) := by
    intro i
    rw [hw,hlen]
    have hnp : 0 < n := by omega
    field_simp
  exact ⟨hlen,hfull,count_equal_events (by omega) hm hd hprob hfull⟩

/-- With the two geometric formulas, the limit heat inequality already
forces integrability, equality in both geometric bounds and a point law. -/
theorem limit_rigidity (hn : 3 ≤ n) (hx : ∀ᵐ ω ∂μ, 1 ≤ X ω)
    {A L V W B : ℝ} (hbridge : B = (2*π/12) * ∫ ω, X ω + 1 ∂μ)
    (hheat : 2*π * ((target n+1)/12) ≤ B)
    (hformula : W = 2 * ∫ ω, G (X ω) ∂μ)
    (hA : 0 < A) (hmixed : A*W ≤ V^2) (hper : 2*V = L)
    (hiso : L^2 / (4*A) = (n:ℝ) * Real.tan (π/n)) :
    W = (n:ℝ) * Real.tan (π/n) ∧ V^2 = A*W ∧
    B = 2*π * ((target n+1)/12) ∧ X =ᵐ[μ] (fun _ => target n) := by
  have ht : 0 < target n := lt_trans zero_lt_one (target_gt_one hn)
  have hi' : Integrable (fun ω => X ω + 1) μ := by
    by_contra hi
    rw [integral_undef hi, mul_zero] at hbridge
    rw [hbridge] at hheat
    exact (not_le.mpr (by positivity)) hheat
  have hi : Integrable X μ := by
    simpa only [Pi.sub_def, add_sub_cancel_right] using hi'.sub (integrable_const (1:ℝ))
  obtain ⟨hw,hv,hx'⟩ := mixed_rigidity hn hx hi (mean_of_bridge hi hbridge hheat)
    hformula hA hmixed hper hiso
  refine ⟨hw,hv,?_,hx'⟩
  have he : (fun ω => X ω + 1) =ᵐ[μ] fun _ => target n + 1 :=
    hx'.add (Filter.EventuallyEq.refl _ _)
  rw [hbridge,integral_congr_ae he,integral_const,probReal_univ,one_smul]
  ring

end Polygon.Angles
