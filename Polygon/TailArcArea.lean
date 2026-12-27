import Polygon.TailFanActual
import Polygon.OrbitFactorArcs

/-! Area in marked coordinates. The reference fan is fixed, and its
triangle Jacobians are quadratic polynomials in the displacement. -/

noncomputable section
namespace Polygon.Tail
open Set MeasureTheory Filter Topology OrbitMark OrbitFactor Physical
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body}

omit [NeZero n] in
lemma Physical.Tiling.area_eq {K : Body} {s : Fin n → Set Plane}
    (h : Tiling K s) (hs : ∀ i, s i ⊆ K.pts) :
    area K = ∑ i, volume.real (s i) := by
  have hi : Integrable (K.pts.indicator (1 : Plane → ℝ)) volume :=
    (integrable_indicator_iff K.compact.measurableSet).mpr
      (integrableOn_const K.compact.measure_lt_top.ne)
  have he := h.integral hi (ae_of_all _ fun _ hx => indicator_of_notMem hx _)
  rw [integral_indicator_one K.compact.measurableSet] at he
  refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
  have hf : EqOn (K.pts.indicator (1 : Plane → ℝ)) (fun _ => 1) (s i) :=
    fun _ hx => indicator_of_mem (hs i hx) _
  rw [setIntegral_congr_fun (h.closed i).measurableSet hf, setIntegral_const,
    smul_eq_mul, mul_one]

lemma reference_area (hn : 3 ≤ n) (hR : Regular n R) :
    area R = ∑ i : Fin n, volume.real (cell i) := by
  apply (Fan.initial hn hR (Fan.tilings hn hR)).area_eq
  rw [hR.2]
  exact Fan.cell_hull (vertex n) (OrbitMark.vertex_sum hn)

/-- The area of the actual convex hull agrees locally with the sum
of the transformed triangle areas. -/
theorem area_fan (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ p in 𝓝 (0 : space n),
      area (body hn hR p) = ∑ i, jac p i * volume.real (cell i) := by
  filter_upwards [Fan.tilings hn hR, Fan.cover_eq hn hR, Fan.positive (n := n)]
    with p hp hc hj
  rw [hp.area_eq (by rw [hc]; exact fun i => subset_iUnion (Fan.moved p) i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    Fan.substitution hn (hj i) (fun _ => 1)

theorem area_contDiffAt (hn : 3 ≤ n) (hR : Regular n R) :
    ContDiffAt ℝ ∞ (fun p => area (body hn hR p)) 0 := by
  have h : ContDiffAt ℝ ∞ (fun p : space n => ∑ i, jac p i * volume.real (cell i)) 0 := by
    apply ContDiffAt.sum
    intro i _
    unfold jac
    fun_prop
  exact h.congr_of_eventuallyEq (area_fan hn hR)

theorem area_path_smooth (hn : 3 ≤ n) (hR : Regular n R) (x : space n) :
    ContDiffAt ℝ ∞ (area ∘ path hn hR x) 0 := by
  have h : ContDiffAt ℝ ∞ (fun p => area (body hn hR p)) ((0 : ℝ) • x) := by
    rw [zero_smul]
    exact area_contDiffAt hn hR
  change ContDiffAt ℝ ∞ ((fun p => area (body hn hR p)) ∘ (fun s : ℝ => s • x)) 0
  exact h.comp 0 (show ContDiffAt ℝ ∞ (fun s : ℝ => s • x) 0 by fun_prop)

theorem area_regular (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (k : ℕ) :
    ShapeRate.regularCoeff k (area ∘ path hn hR x) :=
  ((area_path_smooth hn hR x).of_le (m := k) (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt

end Polygon.Tail
