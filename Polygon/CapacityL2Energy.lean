import Polygon.CapacityHilbert
import Polygon.CapacityLawUniqueness

/-! Recover the actual weighted gradient integrals on the plane
from pointwise scalar multiplication in the ambient L² space. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter Set Side
open scoped Topology ENNReal

variable {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {ι : V →L[ℝ] Strict.Scalar} {D : Calculus ι Ω Strict.Vector} {e : Plane → Ω}

lemma finite_energy (w : Strict.Vector) : IsFiniteMeasure (planeEnergy w) := by
  have hw : MemLp w (↑(2:ℕ)) volume := by simpa using Lp.memLp w
  have hi := hw.integrable_norm_pow (by decide)
  constructor
  rw [planeEnergy,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

omit [CompactSpace Ω] in
lemma plane_weight (w : Strict.Vector) (u : C(Ω,ℝ)) (he : Measurable e) :
    (∫ p, (u p)^2 ∂(planeEnergy w).map e) =
      ∫ p, ‖w p‖^2 * (u (e p))^2 := by
  have hm : Measurable (fun p => ENNReal.ofReal (‖w p‖^2)) :=
    ((Lp.stronglyMeasurable w).measurable.norm.pow_const 2).ennreal_ofReal
  rw [integral_map (f := fun p => (u p)^2) he.aemeasurable (u.continuous.pow 2).aestronglyMeasurable,
    planeEnergy,integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

lemma plane_scalar (w g : Strict.Vector) (r : Plane → ℝ)
    (h : ∀ᵐ p ∂volume, g p = r p • w p) :
    ‖g‖^2 = ∫ p, ‖w p‖^2 * (r p)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [real_inner_self_eq_norm_sq,hp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm]

lemma ActsPointwise.integrate (h : ActsPointwise D e) (he : Measurable e)
    (w : V) (t : D.smooth) :
    (∫ p, (t.val p)^2 ∂D.density w) =
      ∫ p, (t.val p)^2 ∂(planeEnergy (D.field w)).map e := by
  rw [D.integrate,Calculus.field,plane_weight (D.grad w) t.val he]
  exact plane_scalar (D.grad w) _ (fun p => t.val (e p)) (h t w)

theorem ActsPointwise.planar (h : ActsPointwise D e) (he : Measurable e) :
    PlanarGradient D e D.field := by
  refine ⟨fun w => ?_,D.field_sub⟩
  haveI : IsFiniteMeasure (D.density w) := ⟨by rw [D.mass]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (planeEnergy (D.field w)) := finite_energy (D.grad w)
  exact ext_squares D.smooth D.separates (h.integrate he w)

end Polygon.Capacity
