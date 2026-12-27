import Polygon.CornerRateGeometry

/-! Domination for the regular reference in the erosion argument.
The sum of the sampled support numbers determines the total side
length of the outer polygon. Thus the same finite set of second
moments controls every scale, even after sides collapse. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Real Filter Topology Tangential Erosion

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body} {n : ℕ}
  {H : Set Plane} {s : ℝ}

def ProjectionSecond (L : Law Ω) := ∀ θ : ℝ,
  (∫ ω, support (L.path ω) θ ^ 2 ∂L.μ) = 1/2

lemma ProjectionSecond.integrable (hm : ProjectionSecond L) (θ : ℝ) :
    Integrable (fun ω => support (L.path ω) θ ^ 2) L.μ := by
  by_contra hi
  have he := hm θ
  rw [integral_undef hi] at he
  norm_num at he

lemma support_nonneg_of_origin (hc : IsCompact H) (h0 : 0 ∈ H) (θ : ℝ) :
    0 ≤ support H θ := by
  obtain ⟨_,_,_,h⟩ := support_max hc ⟨_,h0⟩ θ
  simpa using h 0 h0

def totalWidth (n : ℕ) (H : Set Plane) := totalSupport n H / apothem n

lemma totalWidth_eq (hn : 3 ≤ n) (H : Set Plane) :
    totalWidth n H = ∑ i : Fin n, width (support H) i := by
  rw [totalWidth,totalSupport,← width_sum hn (support_periodic H),
    mul_div_cancel_left₀ _ (geom hn).2.2.2.ne']

lemma totalWidth_mul (hn : 3 ≤ n) (H : Set Plane) :
    apothem n * totalWidth n H = totalSupport n H := by
  rw [totalWidth,mul_div_cancel₀ _ (geom hn).2.2.2.ne']

lemma width_le_total (hn : 3 ≤ n) (hc : IsCompact H) (h0 : 0 ∈ H) (i : Fin n) :
    width (support H) i ≤ totalWidth n H := by
  rw [totalWidth_eq hn]
  exact Finset.single_le_sum
    (f:=width (support H)) (fun j _ => width_nonneg hc ⟨_,h0⟩ (turn_mem hn)
      (turn_mem hn) (normal j)) (Finset.mem_univ i)

lemma outer_le_total (hn : 3 ≤ n) (hc : IsCompact H) (h0 : 0 ∈ H) :
    volume.real (outer n H) ≤ apothem n * totalWidth n H ^ 2 := by
  rw [outer_area_formula hn hc ⟨_,h0⟩,areaForm]
  have hp := (geom hn).2.2.2
  have h : (∑ i : Fin n, support H (normal i) * width (support H) i) ≤
      apothem n * totalWidth n H ^ 2 := by
    rw [sq,← mul_assoc,totalWidth_mul hn,totalSupport,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (width_le_total hn hc h0 i) (support_nonneg_of_origin hc h0 _)
  linarith only [h,mul_nonneg hp.le (sq_nonneg (totalWidth n H))]

lemma large_scale_bound {A u a w s : ℝ} (hu : 0 ≤ u) (hu' : u ≤ A)
    (ha : 0 < a) (hs : 0 < s) (hw : 1 ≤ s*w) :
    ‖(u - A + s*(a*w))/s^2‖ ≤ (A+a)*w^2 := by
  have hA := hu.trans hu'
  have h1 : 1 ≤ (s*w)^2 := one_le_pow₀ hw
  have h2 : s*w ≤ (s*w)^2 := by nlinarith only [hw]
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < s^2),div_le_iff₀ (by positivity)]
  apply abs_le.mpr
  constructor
  · linarith only [hu,mul_le_mul_of_nonneg_left h1 hA,
      mul_nonneg ha.le (sq_nonneg (s*w)),mul_nonneg ha.le (zero_le_one.trans hw)]
  · linarith only [hu',mul_le_mul_of_nonneg_left h2 ha.le,mul_nonneg hA (sq_nonneg (s*w))]

lemma regular_deviation_bound (hn : 3 ≤ n) (hK : Regular n K) {ω : Ω}
    (hc : IsCompact (L.path ω)) (hs : 0 < s) :
    ‖deviation L K (fun ω => totalSupport n (L.path ω)) s ω‖ ≤
      (area K + apothem n) * totalWidth n (L.path ω)^2 := by
  have h0 := L.origin ω
  by_cases h : ∀ i : Fin n, s * width (support (L.path ω)) i ≤ 1
  · have he : deviation L K (fun ω => totalSupport n (L.path ω)) s ω =
        volume.real (outer n (L.path ω)) := by
      rw [deviation,sample,regular_mixed hn hK hc ⟨_,h0⟩ hs.le h,totalSupport]
      field_simp
      ring
    rw [he,Real.norm_of_nonneg measureReal_nonneg]
    exact (outer_le_total hn hc h0).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (area_pos K).le) (sq_nonneg _))
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨hu,hu'⟩ := sample_bounds L K s ω
  rw [deviation,← totalWidth_mul hn]
  exact large_scale_bound hu hu' (geom hn).2.2.2 hs
    (hi.le.trans (mul_le_mul_of_nonneg_left (width_le_total hn hc h0 i) hs.le))

lemma totalSupport_integrable (hm : ProjectionMean L) (n : ℕ) :
    Integrable (fun ω => totalSupport n (L.path ω)) L.μ :=
  integrable_finsetSum _ (fun i _ => hm.integrable (normal i))

lemma totalWidth_sq_integrable (hm : ProjectionMean L) (h₂ : ProjectionSecond L) (n : ℕ) :
    Integrable (fun ω => totalWidth n (L.path ω)^2) L.μ := by
  have ht := totalSupport_integrable hm n
  have hi : Integrable (fun ω => ∑ i : Fin n, support (L.path ω) (normal i)^2) L.μ :=
    integrable_finsetSum _ (fun i _ => h₂.integrable (normal i))
  have hh : Integrable (fun ω => totalSupport n (L.path ω)^2) L.μ := by
    apply (hi.const_mul (n:ℝ)).mono' (ht.aemeasurable.pow_const 2).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [totalSupport] using
      (show (∑ i : Fin n, support (L.path ω) (normal i))^2 ≤
        (Finset.univ : Finset (Fin n)).card * ∑ i : Fin n, support (L.path ω) (normal i)^2
        from sq_sum_le_card_mul_sum_sq)
  simpa only [totalWidth,div_pow] using hh.div_const (apothem n^2)

lemma regular_outer_integrable (hn : 3 ≤ n) (hc : ∀ ω, IsCompact (L.path ω))
    (hm : ProjectionMean L) (h₂ : ProjectionSecond L) :
    Integrable (fun ω => volume.real (outer n (L.path ω))) L.μ := by
  have ht (θ : ℝ) : AEMeasurable (fun ω => support (L.path ω) θ) L.μ :=
    (hm.integrable θ).aemeasurable
  have hmeas : AEMeasurable (fun ω => volume.real (outer n (L.path ω))) L.μ := by
    simp_rw [fun ω => outer_area_formula hn (hc ω) ⟨_,L.origin ω⟩]
    unfold areaForm width edgeWidth edgeOffset
    fun_prop
  apply ((totalWidth_sq_integrable hm h₂ n).const_mul (apothem n)).mono'
    hmeas.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact outer_le_total hn (hc ω) (L.origin ω)

lemma regular_exact_eventually (hn : 3 ≤ n) (hK : Regular n K) {ω : Ω}
    (hc : IsCompact (L.path ω)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), deviation L K (fun ω => totalSupport n (L.path ω)) s ω =
      volume.real (outer n (L.path ω)) := by
  filter_upwards [self_mem_nhdsWithin,sample_eventually hn hK hc] with s (hs : 0 < s) he
  rw [deviation,he]
  field_simp
  ring

/-- The regular body satisfies all the pathwise and integrability
requirements of the exact-spectrum argument. No Schilder bound or
two-dimensional distributional identity enters this construction. -/
def regularBounds (hn : 3 ≤ n) (hK : Regular n K) (hc : ∀ ω, IsCompact (L.path ω))
    (hm : ProjectionMean L) (h₂ : ProjectionSecond L) : Bounds L K where
  length ω := totalSupport n (L.path ω)
  outer ω := volume.real (outer n (L.path ω))
  envelope ω := (area K + apothem n) * totalWidth n (L.path ω)^2
  length_int := totalSupport_integrable hm n
  outer_int := regular_outer_integrable hn hc hm h₂
  envelope_int := (totalWidth_sq_integrable hm h₂ n).const_mul _
  mean := by
    rw [regular_perimeter hn hK]
    unfold totalSupport
    rw [integral_finsetSum _ (fun i _ => hm.integrable (normal i))]
    simp [hm _,mul_comm]
  measurable := by
    haveI := L.prob
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact ((((sample_integrable L K hs).sub (integrable_const _)).add
      ((totalSupport_integrable hm n).const_mul s)).div_const (s^2)).aestronglyMeasurable
  bound := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact Eventually.of_forall fun ω => regular_deviation_bound hn hK (hc ω) hs
  upper := by
    filter_upwards with ω b hb
    filter_upwards [regular_exact_eventually hn hK (hc ω)] with s he
    exact he.trans_lt hb

end Polygon.CornerRate
