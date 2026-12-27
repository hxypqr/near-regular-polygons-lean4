import Polygon.OrbitHexWaveSommerfeldTemporalExchange
import Polygon.OrbitHexWaveSommerfeldTemporalDecay

/-! Weighted L¹ control for every physical time moment of the true kernel.
The only angular requirement is a lower bound on the interior opening. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate
open CornerRate.Angle.Sommerfeld

variable (W : Slab) {C : Cutoff} (hc : Away C) {δ a : ℝ}

lemma response_meas (hd : δ ∈ Ioo 0 π) {Ω : Type} [MeasurableSpace Ω]
    {x y : Ω → Plane} {u : Ω → ℝ} (hx : Measurable x) (hy : Measurable y) (hu : Measurable u)
    (h t : ℝ) : Measurable (fun z => response W hc δ (x z) (y z) h t (u z)) := by
  let Q := fun z => ((2*π*h)⁻¹ • (pulse W hc h t (u z) *
    (Sector.retardedPair δ (x z) (y z) (u z):ℂ)))
  have hq : Measurable Q :=
    (measurable_const (a:=(2*π*h)⁻¹)).smul (((pulse_cont W hc h t).measurable.comp hu).mul
      (Complex.continuous_ofReal.measurable.comp (Sector.retarded_pair_meas hd hx hy hu)))
  have he : (fun z => response W hc δ (x z) (y z) h t (u z)) =
      (u ⁻¹' Ioc W.lo W.hi).indicator Q := by
    ext1 z
    by_cases hz : u z ∈ Ioc W.lo W.hi <;> simp [Q,response,hz]
  rw [he]
  exact hq.indicator (measurableSet_Ioc.preimage hu)

theorem moment_integral (ha : 0 < a) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Ioo (0:ℝ) π, a ≤ π-δ → ∀ (x y : Plane) (h t : ℝ),
    0 < h → h ≤ 1 →
    let f := fun u => |u-t|^j * ‖response W hc δ x y h t u‖
    Integrable f ∧ (∫ u, f u) ≤ M * h^j / h^2 := by
  obtain ⟨B,hB,hb⟩ := pulse_decay W hc j
  have hA : 0 ≤ Sector.cost 1 a := by unfold Sector.cost; positivity
  refine ⟨(2*π)⁻¹*B*(2*Sector.cost 1 a),by positivity,fun δ hd hδ x y h t hh hu => ?_⟩
  let d := (2*π*h)⁻¹ * (B*h^j/h)
  have hd₀ : 0 ≤ d := by unfold d; positivity
  let f := fun u => |u-t|^j * ‖response W hc δ x y h t u‖
  let g := fun u => |testing 1 u * Sector.retardedPair δ x y u|
  have hi : IntegrableOn g (Ioi (0:ℝ)) := (Sector.Test.integrable hd x y).abs
  have hj := (hi.integrable_indicator measurableSet_Ioi).const_mul d
  have hm : Measurable f :=
    (show Measurable (fun u => |u-t|^j) by fun_prop).mul
      (response_meas W hc hd measurable_const measurable_const measurable_id h t).norm
  have he (u : ℝ) : f u ≤ d * (Ioi (0:ℝ)).indicator g u := by
    by_cases hs : u ∈ Ioc W.lo W.hi
    · have hp := W.pos.trans hs.1
      unfold f response g d
      rw [indicator_of_mem hs,indicator_of_mem (show u ∈ Ioi (0:ℝ) from hp),
        norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*π*h)⁻¹),norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_pos (show 0 < testing 1 u by unfold testing; positivity)]
      rw [mul_left_comm (|u-t|^j),← mul_assoc (|u-t|^j),mul_assoc ((2*π*h)⁻¹) (B*h^j/h),
        ← mul_assoc (B*h^j/h)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb h hh hu t u hs)
        (abs_nonneg _)) (by positivity)
    have hg : 0 ≤ (Ioi (0:ℝ)).indicator g u :=
      indicator_nonneg (fun _ _ => abs_nonneg _) _
    simpa only [f,response,indicator_of_notMem hs,norm_zero,mul_zero] using
      mul_nonneg hd₀ hg
  have hI : Integrable f := hj.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (show 0 ≤ f u by unfold f; positivity)]
      exact he u)
  refine ⟨hI,(integral_mono hI hj he).trans ?_⟩
  rw [integral_const_mul,integral_indicator measurableSet_Ioi]
  refine (mul_le_mul_of_nonneg_left ((Sector.retarded_bound hd zero_lt_one x y).trans
    (mul_le_mul_of_nonneg_left (cost_mono ha hδ) (by norm_num))) hd₀).trans_eq ?_
  unfold d
  ring

end Polygon.Hexagon.Packet.Spectral.Temporal
