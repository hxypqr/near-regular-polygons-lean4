import Polygon.CapacityReference

/-! Existence of suitable side charts for any sequence of aligned
convex bodies converging to the reference regular polygon. -/
noncomputable section
namespace Polygon.Capacity.Side
open Filter Metric Set Tangential
open scoped Topology RealInnerProductSpace

theorem regular_sections {R : Body} {n : ℕ} {K : ℕ → Body}
    (hn : 3 ≤ n) (hR : Regular n R)
    (hd : Tendsto (fun i => hausdorffDist (K i).pts R.pts) atTop (𝓝 0)) (k : Fin n) :
    ∃ c v : ℕ → Plane, Tendsto c atTop (𝓝 (apothem n • Contact.normal n k)) ∧
      Tendsto v atTop (𝓝 (Contact.normal n k)) ∧
      (∀ᶠ i in atTop, c i ∈ (K i).pts ∧ ‖v i‖ = 1 ∧
        ∀ x ∈ (K i).pts, ⟪v i,x⟫ ≤ ⟪v i,c i⟫) ∧
      Sections (fun i => frame (c i) (v i) ⁻¹' (K i).pts) := by
  let a := apothem n
  let u := Contact.normal n k
  let ε := fun i => hausdorffDist (K i).pts R.pts + step i
  have ha : 0 < a := (geom hn).2.2.2
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_add] using hd.add step_lim
  have he (i) : ∃ (r : ℝ) (v : Plane), ε i < a →
      (r • u ∈ (K i).pts ∧ ‖v‖ = 1 ∧ ∀ x ∈ (K i).pts, ⟪v,x⟫ ≤ ⟪v,r • u⟫) ∧
        |r-a| ≤ ε i ∧ a * ‖v-u‖^2 ≤ 4 * ε i := by
    by_cases h : ε i < a
    · have hdist : hausdorffDist (K i).pts R.pts < ε i :=
        lt_add_of_pos_right _ (step_pos i)
      obtain ⟨D⟩ := Contact.regular hn hR h hdist k
      exact ⟨D.radius,D.normal,fun _ => ⟨⟨D.contact,D.unit,D.support⟩,D.radial,D.deviation⟩⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose r v hv using he
  have hh := ht.eventually_lt_const ha
  let c := fun i => r i • u
  have hc : Tendsto c atTop (𝓝 (a • u)) := by
    have hr : Tendsto r atTop (𝓝 a) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
      filter_upwards [hh] with i hi
      rw [Real.dist_eq]
      exact (hv i hi).2.1
    exact hr.smul_const u
  have hnorm : Tendsto v atTop (𝓝 u) := by
    have ht' := (ht.const_mul 4).div_const a
    rw [mul_zero,zero_div] at ht'
    have hsq : Tendsto (fun i => ‖v i-u‖^2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
        (hh.mono fun i hi => (le_div_iff₀' ha).mpr (hv i hi).2.2) ht'
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  have hsup : ∀ᶠ i in atTop, c i ∈ (K i).pts ∧ ‖v i‖ = 1 ∧
      ∀ x ∈ (K i).pts, ⟪v i,x⟫ ≤ ⟪v i,c i⟫ :=
    hh.mono fun i hi => (hv i hi).1
  have h0 : (0:Plane) ∈ interior R.pts :=
    interior_maximal (ball_subset_closedBall.trans (Contact.inball hn hR))
      isOpen_ball (mem_ball_self ha)
  exact ⟨c,v,hc,hnorm,hsup,frames hd hc hnorm hsup
    (normal_interior ha h0 (regular_span hn hR k))⟩

end Polygon.Capacity.Side
