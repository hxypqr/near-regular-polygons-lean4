import Polygon.CapacityLocalization

/-! Concentration of the energy measure on the boundary. For tests
supported in the limiting interior or exterior the product with the
ground-state projection belongs to the inner domain for large indices. -/
noncomputable section
namespace Polygon.Capacity.Localization
open MeasureTheory Filter Real Set
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : ℕ → ℕ → ℝ}
    {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {Y Ω T : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure Y} {g : ℕ → Y → ℝ} (L : Localization C g μ Ω T)

theorem vanishes (hE : ∀ i, 0 < (P i).energy 0) {t : T}
    (ht : ∀ᶠ i in atTop, L.mult t ((P i).missing 0) ∈ (P i).K) :
    ∀ᵐ a ∂μ, L.restrict t a = 0 := by
  obtain ⟨A,hA,ha⟩ := L.parts t
  obtain ⟨B,hb⟩ := L.product_rule t
  have hlim := (C.missing_small 0).const_mul (A+B)
  rw [mul_zero] at hlim
  have hh : √(∫ a, (L.restrict t a)^2 ∂μ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto (L.weak t).sqrt hlim
    filter_upwards [ht,ha,hb] with i hi hi' hi''
    let w := (P i).missing 0
    let u := L.mult t w
    have hw : 0 < ‖w‖ := by
      have h : 0 < ‖w‖^2 := hE i
      exact lt_of_le_of_ne (norm_nonneg _) (by intro hz; rw [← hz] at h; norm_num at h)
    have hu : ‖u‖ ≤ A*‖C.inclusion w‖ := by
      have h := hi' u hi
      change |⟪u,u⟫| ≤ A*‖C.inclusion w‖ * ‖u‖ at h
      rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
      by_cases hz : ‖u‖ = 0
      · rw [hz]; positivity
      rw [sq] at h
      exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    rw [← mul_div_assoc,le_div_iff₀ hw,mul_comm _ ‖w‖]
    have h₁ := (abs_le.mp hi'').1
    change -(B*‖C.inclusion w‖) ≤ ‖u‖ - ‖w‖ * _ at h₁
    unfold w u at *
    linarith
  have hz : (∫ a, (L.restrict t a)^2 ∂μ) = 0 := by
    have h := le_antisymm hh (sqrt_nonneg _)
    have hs := sq_sqrt (show 0 ≤ ∫ a, (L.restrict t a)^2 ∂μ from
      integral_nonneg fun _ => sq_nonneg _)
    rwa [h,zero_pow (by decide : 2 ≠ 0),eq_comm] at hs
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun a => sq_nonneg (L.restrict t a)) (L.integrable t)).mp hz
  filter_upwards [he] with a ha
  exact sq_eq_zero_iff.mp ha

/-- The countable subcover argument enables different local cutoffs
at all points away from the boundary. -/
theorem support [TopologicalSpace Y] [SecondCountableTopology Y]
    (hE : ∀ i, 0 < (P i).energy 0) {s : Set Y}
    (hsep : ∀ a ∉ s, ∃ t : T, Continuous (L.restrict t) ∧ L.restrict t a ≠ 0 ∧
       ∀ᶠ i in atTop, L.mult t ((P i).missing 0) ∈ (P i).K) :
    ∀ᵐ a ∂μ, a ∈ s := by
  let S := {U : Set Y | IsOpen U ∧ ∀ᵐ a ∂μ, a ∉ U}
  obtain ⟨W,hc,hw,he⟩ := TopologicalSpace.isOpen_sUnion_countable S (fun _ h => h.1)
  have hn : ∀ᵐ a ∂μ, ∀ U ∈ W, a ∉ U := (ae_ball_iff hc).mpr (fun _ h => (hw h).2)
  filter_upwards [hn] with a ha
  by_contra has
  obtain ⟨t,hcont,ht,hm⟩ := hsep a has
  have hu : {z | L.restrict t z ≠ 0} ∈ S := by
    refine ⟨isOpen_ne_fun hcont continuous_const,?_⟩
    filter_upwards [L.vanishes hE hm] with b hb
    exact fun h => h hb
  have hmem : a ∈ ⋃₀ W := by
    rw [he]
    exact mem_sUnion.mpr ⟨_,hu,ht⟩
  obtain ⟨U,hU,hU'⟩ := mem_sUnion.mp hmem
  exact ha U hU hU'

end Polygon.Capacity.Localization
