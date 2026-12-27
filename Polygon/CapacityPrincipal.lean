import Polygon.CapacityHilbert

/-! The principal gradient term of the localized Sobolev test controls
the actual residual measure, by an almost-everywhere comparison. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Set Side
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {e : Plane → Ω} {s : Set Plane} {w g : Strict.Vector} {u : C(Ω,ℝ)}

/-- In the application a is the cutoff, set equal to zero outside
the inner body. The comparison is needed only where the energy lives. -/
def Principal (e : Plane → Ω) (s : Set Plane) (u : C(Ω,ℝ)) (w g : Strict.Vector) : Prop :=
  ∀ᵐ p ∂volume, ∃ a : ℝ, g p = a^2 • w p ∧ (p ∉ s → w p ≠ 0 → |u (e p)| ≤ |a|)

theorem Principal.bound (h : Principal e s u w g) (he : Measurable e) (hs : MeasurableSet s) :
    |∫ y, (u y)^2 ∂((planeEnergy w).restrict sᶜ).map e| ≤ ⟪w,g⟫ := by
  have hm : Measurable (fun p => ENNReal.ofReal (‖w p‖^2)) :=
    ((Lp.stronglyMeasurable w).measurable.norm.pow_const 2).ennreal_ofReal
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),L2.inner_def,
    integral_map (f := fun p => (u p)^2) he.aemeasurable (u.continuous.pow 2).aestronglyMeasurable,
    planeEnergy,restrict_withDensity hs.compl,integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_indicator hs.compl]
  apply integral_mono_of_nonneg _ (L2.integrable_inner (𝕜 := ℝ) w g)
  · filter_upwards [h] with p hp
    obtain ⟨a,ha,hc⟩ := hp
    rw [ha,real_inner_smul_right,real_inner_self_eq_norm_sq]
    by_cases hs' : p ∈ s
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hs')]
      positivity
    rw [indicator_of_mem (show p ∈ sᶜ from hs'),ENNReal.toReal_ofReal (sq_nonneg _),
      smul_eq_mul,mul_comm]
    by_cases hw : w p = 0
    · simp [hw]
    have hle := pow_le_pow_left₀ (abs_nonneg _) (hc hs' hw) 2
    rw [sq_abs,sq_abs] at hle
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  filter_upwards with p
  exact indicator_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) p

end Polygon.Capacity
