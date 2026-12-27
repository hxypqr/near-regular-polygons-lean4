import Polygon.CornerRateTangent

/-! An alternative to the joint-moment assumption. Evaluate the
same erosion on the tangential polygon, then identify its expected
outer area by the classical heat coefficient for that polygon. -/

noncomputable section
namespace Polygon.CornerRate.Cyclic
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω}
  {m : ℕ} {θ δ : Fin m → ℝ} {H : Set Plane} (F : Cyclic θ δ)

def linearTerm (θ δ : Fin m → ℝ) (H : Set Plane) :=
  ∑ i, (support H (θ i)+support H (θ i+δ i)) * tan (δ i/2)

lemma gap_expand {d : ℝ} (hd : d ∈ Ioo 0 π) (a b s : ℝ) :
    gapArea d (1-s*a) (1-s*b) =
      gapArea d 1 1 - s*((a+b)*tan (d/2)) + s^2*gapArea d a b := by
  rw [← gap_disk_value hd]
  unfold gapArea
  ring

lemma exact_poly (hc : IsCompact H) (h0 : 0 ∈ H) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      volume.real (erode F.tangentBody.pts s (convexHull ℝ H)) = area F.tangentBody -
        s * linearTerm θ δ H + s^2 * fanSum θ δ H := by
  have hlim : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, 0 < 1-s*support H (θ i) := by
    rw [eventually_all]
    intro i
    have ht := (hlim.mul_const (support H (θ i))).const_sub 1
    rw [zero_mul,sub_zero] at ht
    exact ht.eventually (lt_mem_nhds zero_lt_one)
  let D := closedBall (0:Plane) 1
  have harea : area F.tangentBody = fanSum θ δ D := by
    change volume.real (tangentSet θ) = _
    rw [tangent_eq]
    exact F.area_fan (isCompact_closedBall (0:Plane) 1)
      ⟨0,mem_closedBall_self zero_le_one⟩ (fun _ => by rw [unit_support]; norm_num)
  filter_upwards [F.active_data hc h0,hpos] with s he hp
  let E := erode F.tangentBody.pts s (convexHull ℝ H)
  obtain ⟨hec,hne,hv,hE⟩ := he
  have hE' : volume.real E = fanSum θ δ E :=
    (congrArg volume.real hE).trans (F.area_fan hec hne (fun i => (hp i).trans_eq (hv i).symm))
  change volume.real E = _
  rw [hE',harea,fanSum,fanSum,linearTerm,fanSum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold gapSample D
  rw [unit_support,unit_support,F.ahead E,hv,hv,← F.ahead H,gap_expand (F.gap i)]

lemma length_unique (D : Bounds L F.tangentBody)
    (hc : ∀ᵐ ω ∂L.μ, IsCompact (L.path ω)) :
    ∀ᵐ ω ∂L.μ, D.length ω = linearTerm θ δ (L.path ω) := by
  have ht : Tendsto step atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall step_pos⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually D.bound)
  have hb : ∀ᵐ ω ∂L.μ, ∀ i : ℕ, N ≤ i → ‖D.error (step i) ω‖ ≤ D.envelope ω := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : N ≤ i
    · filter_upwards [hN i hi] with ω hω _
      exact hω
    exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [hc,hb] with ω hω hw
  let A := fanSum θ δ (L.path ω)
  have hz := step_lim.mul_const (D.envelope ω + ‖A‖)
  rw [zero_mul] at hz
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (show Tendsto (fun _ : ℕ => D.length ω - linearTerm θ δ (L.path ω))
    atTop (𝓝 (D.length ω - linearTerm θ δ (L.path ω))) from tendsto_const_nhds)
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_ge_atTop N,ht.eventually (F.exact_poly hω (L.origin ω))]
    with i hi he
  have hs := step_pos i
  have heq : D.length ω - linearTerm θ δ (L.path ω) = step i * (D.error (step i) ω - A) := by
    rw [Bounds.error,deviation,sample,he]
    unfold A
    field_simp
    ring
  rw [heq,norm_mul,Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hw i hi) le_rfl)) hs.le

/-- The numerical corner is identified without a joint support law. -/
theorem corner_limit (D : Bounds L F.tangentBody) (hc : ∀ ω, IsCompact (L.path ω)) :
    Tendsto (corner F.tangentBody) (𝓝[>] 0) (𝓝 (∫ ω, fanSum θ δ (L.path ω) ∂L.μ)) := by
  have hlim : ∀ᵐ ω ∂L.μ, Tendsto (fun s => D.error s ω) (𝓝[>] (0:ℝ))
      (𝓝 (fanSum θ δ (L.path ω))) := by
    filter_upwards [F.length_unique D (Eventually.of_forall hc)] with ω he
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,F.exact_poly (hc ω) (L.origin ω)]
      with s (hs : 0 < s) hs'
    rw [Bounds.error,deviation,sample,hs',he]
    field_simp
    ring
  exact (tendsto_integral_filter_of_dominated_convergence D.envelope D.measurable
    D.bound D.envelope_int hlim).congr' (D.integral.mono fun _ he => he.symm)

end Polygon.CornerRate.Cyclic
