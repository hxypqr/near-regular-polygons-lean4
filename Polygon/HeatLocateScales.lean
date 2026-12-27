import Polygon.RegularInverse

/-! # Recovering three coefficients at separated erosion scales

For exact agreement at s, s², s³ one needs a sharp upper bound on the
quadratic residual only at the largest scale. At the two smaller scales
bounded residuals suffice. No second difference of the moving erosion
area is estimated. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Real MeasureTheory Angles
variable {P R K : Body} {s : ℝ}

private def linearTerm (K : Body) := √(π/8) * perimeter K

private theorem matching_node (hs : 0 < s) (h : scaled P s = scaled R s) :
    area P - area R - s * (linearTerm P - linearTerm R) +
      s^2 * (corner P s - corner R s) = 0 := by
  rw [corner,corner,h,← sub_div,mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
  unfold linearTerm
  ring

private def residue (P R : Body) (s : ℝ) := corner P s - corner R s

private theorem eliminate (hs : 0 < s) (h₁ : scaled P s = scaled R s)
    (h₂ : scaled P (s^2) = scaled R (s^2)) (h₃ : scaled P (s^3) = scaled R (s^3)) :
    residue P R s = (s+s^2)*residue P R (s^2) - s^3*residue P R (s^3) ∧
    (1-s)*(linearTerm P - linearTerm R) =
      s^2*residue P R (s^2) - s^4*residue P R (s^3) ∧
    area P - area R = s^2*(linearTerm P - linearTerm R) - s^4*residue P R (s^2) := by
  have e₁ := matching_node hs h₁
  have e₂ := matching_node (pow_pos hs 2) h₂
  have e₃ := matching_node (pow_pos hs 3) h₃
  unfold residue
  refine ⟨mul_left_cancel₀ (pow_ne_zero 3 hs.ne') ?_,
    mul_left_cancel₀ (pow_ne_zero 2 hs.ne') ?_,?_⟩
  · linear_combination s*e₁ - (1+s)*e₂ + e₃
  · linear_combination e₃ - e₂
  · linear_combination e₂

theorem separated_coefficients {P : ℕ → Body} {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0))
    (ha : Tendsto (fun i => area (P i)) atTop (𝓝 (area K)))
    (hp : Tendsto (fun i => perimeter (P i)) atTop (𝓝 (perimeter K)))
    {M : ℝ} (hM : ∀ᶠ i in atTop, ∀ t : ℝ, 0 < t →
      |corner (P i) t| ≤ M ∧ |corner R t| ≤ M)
    (h : ∀ i, scaled (P i) (s i) = scaled R (s i) ∧
      scaled (P i) (s i^2) = scaled R (s i^2) ∧ scaled (P i) (s i^3) = scaled R (s i^3)) :
    area K = area R ∧ perimeter K = perimeter R ∧
    Tendsto (fun i => corner (P i) (s i) - corner R (s i)) atTop (𝓝 0) := by
  obtain ⟨hs₀,hs'⟩ := tendsto_nhdsWithin_iff.mp hs
  have e := hs'.mono fun i hpos => eliminate (show 0 < s i from hpos)
    (h i).1 (h i).2.1 (h i).2.2
  have hb (k : ℕ) : IsBoundedUnder (· ≤ ·) atTop
      ((fun x : ℝ => ‖x‖) ∘ fun i => residue (P i) R (s i^k)) := by
    apply isBoundedUnder_of_eventually_le (a:=M+M)
    filter_upwards [hM,hs'] with i hi hpos
    obtain ⟨h₁,h₂⟩ := hi _ (pow_pos (show 0 < s i from hpos) k)
    rw [Function.comp_apply,Real.norm_eq_abs,residue]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  have h₂ : Tendsto (fun i => s i^2) atTop (𝓝 0) := by simpa using hs₀.pow 2
  have h₃ : Tendsto (fun i => s i^3) atTop (𝓝 0) := by simpa using hs₀.pow 3
  have h₄ : Tendsto (fun i => s i^4) atTop (𝓝 0) := by simpa using hs₀.pow 4
  have h₁₂ : Tendsto (fun i => s i+s i^2) atTop (𝓝 0) := by simpa using hs₀.add h₂
  have hl : Tendsto (fun i => linearTerm (P i) - linearTerm R) atTop
      (𝓝 (linearTerm K - linearTerm R)) := (hp.const_mul _).sub_const _
  refine ⟨?_,?_,?_⟩
  · have ht := (h₂.mul hl).sub (h₄.zero_mul_isBoundedUnder_le (hb 2))
    rw [zero_mul,sub_zero] at ht
    exact sub_eq_zero.mp (tendsto_nhds_unique (ha.sub_const (area R))
      (ht.congr' (e.mono fun _ hi => hi.2.2.symm)))
  · have ht := (h₂.zero_mul_isBoundedUnder_le (hb 2)).sub
      (h₄.zero_mul_isBoundedUnder_le (hb 3))
    have he := (hs₀.const_sub 1).mul hl
    rw [sub_zero,one_mul] at he
    rw [sub_zero] at ht
    exact mul_left_cancel₀ (by positivity : √(π/8) ≠ 0)
      (sub_eq_zero.mp (tendsto_nhds_unique he (ht.congr' (e.mono fun _ hi => hi.2.1.symm))))
  · have ht := (h₁₂.zero_mul_isBoundedUnder_le (hb 2)).sub
      (h₃.zero_mul_isBoundedUnder_le (hb 3))
    rw [sub_zero] at ht
    exact ht.congr' (e.mono fun _ hi => hi.1.symm)

/-- Geometric equality only needs a one-sided comparison of corner
coefficients after the first two coefficients have been identified. -/
theorem rigid_coefficients {n : ℕ} (hn : 3 ≤ n) (hR : Regular n R)
    (D : ErosionInputs n R) (ha : area K = area R) (hp : perimeter K = perimeter R)
    (hb : (2*π/12)*(target n+1) ≤ (D.normals K).B) : Congruent K R := by
  let N := D.normals K
  haveI : IsProbabilityMeasure N.law := N.prob
  have hm : 2*π * ((target n+1)/12) ≤ N.B := by
    rw [show 2*π*((target n+1)/12) = (2*π/12)*(target n+1) by ring]
    exact hb
  have hiso : perimeter K ^ 2 / (4 * area K) = (n:ℝ) * tan (π/n) := by
    rw [ha,hp,D.ratio]
  obtain ⟨hx,hb',hw⟩ := limit_formulas N.measurable N.weights N.bound N.lengths_pos
    N.limit N.bridge N.disk
  obtain ⟨_,hv,_,heq⟩ := limit_rigidity (X := fun x => Angles.ratio (N.X x)) hn hx
    hb' hm hw (area_pos K) N.mixed N.support hiso
  obtain ⟨hlen,_,hf,hcount⟩ := regular_gaps
    (E := fun i => Set.Ioo (N.a i) (N.a i + N.δ i)) hn N.positive
    (fun _ => measurableSet_Ioo) N.disjoint N.measure
    (fun i => by
      filter_upwards [N.gap_val i] with x h hx'
      exact congrArg Angles.ratio (h hx'))
    (by
      filter_upwards [N.outside] with x h hx'
      simp [Angles.ratio,h hx']) heq
  have heq' := N.equalCase hv
  rw [support_of_equal_gaps (by omega : 0 < n) hf hcount hlen N.left N.right N.disjoint N.arcs] at heq'
  exact Tangential.rigidity hn hR (area_pos R) ha heq'

end Polygon.HeatSample
