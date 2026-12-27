import Polygon.CapacityLocalization
import Polygon.CapacityGround

/-! Relative energy, spectral shifts and the limiting boundary measure. -/
noncomputable section
namespace Polygon.Capacity.Localization
open MeasureTheory Filter Real
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : ℕ → ℕ → ℝ}
    {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {Y Ω T : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure Y} {g : ℕ → Y → ℝ} (L : Localization C g μ Ω T)

private lemma normalize {u w a b M ε : ℝ} (hw : 0 < w)
    (h : |u - w*a| ≤ 2*ε*w + M*b) :
    |u/w - a| ≤ 2*ε + M * (b/w) := by
  rw [show u/w - a = (u - w*a)/w by field_simp,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  rw [add_mul, mul_assoc M,div_mul_cancel₀ _ hw.ne']
  exact h

/-- Projecting a smooth multiple of the ground state incurs an error
controlled by its mass and the multiplier approximation. -/
theorem comparison (hE : ∀ i, 0 < (P i).energy 0) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : T) (A : ℝ), (∀ z, |(L.restrict t z)^2 - (g j z)^2| ≤ ε^2) ∧
    ∀ᶠ i in atTop, |‖(P i).missing j‖ / ‖(P i).missing 0‖ -
      √(∫ z, (L.test t z)^2 ∂(L.measures i))| ≤
      2*ε + A * (‖C.inclusion ((P i).missing 0)‖ / ‖(P i).missing 0‖) := by
  obtain ⟨t,M,hh,ha⟩ := L.approximation j ε he
  obtain ⟨B,hb⟩ := L.product_rule t
  obtain ⟨A,hA,hp⟩ := L.parts t
  refine ⟨t,A+2*M+B,hh,?_⟩
  filter_upwards [ha,hb,hp] with i ha' hb' hp'
  let w := (P i).missing 0
  let v := (P i).missing j - L.quotient i j w
  have hw : w ∈ (P i).Q := (P i).Q.smul_mem _ ((P i).Q.sub_mem
    ((P i).q_mem _) ((P i).nested ((P i).k_mem _)))
  have hv : v ∈ (P i).K :=
    (P i).quotient_modulo j _ (L.preserves i j) (L.identifies i j)
  have hw' : 0 < ‖w‖ := by
    have h : 0 < ‖w‖^2 := hE i
    exact lt_of_le_of_ne (norm_nonneg _) (by intro hz; rw [← hz] at h; norm_num at h)
  have he' : ‖(P i).missing j - L.mult t w - v‖ ≤ ε*‖w‖ + M*‖C.inclusion w‖ := by
    rw [show (P i).missing j - L.mult t w - v = L.quotient i j w - L.mult t w by
      unfold v
      abel]
    exact ha' w hw
  have hm := projection_estimate (mul_nonneg hA (norm_nonneg (C.inclusion w)))
    ((P i).missing_orthogonal j hv) (hp' v hv) he'
  apply normalize hw'
  refine (abs_sub_le _ ‖L.mult t w‖ _).trans ((add_le_add hm hb').trans ?_)
  change A*‖C.inclusion w‖ + 2*(ε*‖w‖+M*‖C.inclusion w‖) + B*‖C.inclusion w‖ ≤
    2*ε*‖w‖ + (A+2*M+B)*‖C.inclusion w‖
  exact le_of_eq (by ring)

variable [IsProbabilityMeasure μ]
include L

theorem norm_limit (hE : ∀ i, 0 < (P i).energy 0) (j : ℕ)
    (hg : Integrable (fun z => (g j z)^2) μ) :
    Tendsto (fun i => ‖(P i).missing j‖ / ‖(P i).missing 0‖) atTop
      (𝓝 (√(∫ z, (g j z)^2 ∂μ))) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  have he : 0 < δ/6 := by positivity
  obtain ⟨t,A,hg',ha⟩ := L.comparison hE j he
  have hr := root_integral_close he (L.integrable t) hg hg'
  have hb := Metric.tendsto_nhds.mp (L.weak t).sqrt _ he
  have hc := (C.missing_small 0).const_mul A
  rw [mul_zero] at hc
  filter_upwards [ha,hb,hc.eventually (gt_mem_nhds he)] with i hi hj hk
  simp only [dist_eq] at hj ⊢
  refine (abs_sub_le _ (√(∫ z, (L.test t z)^2 ∂(L.measures i))) _).trans_lt ?_
  refine (add_le_add hi (abs_sub_le _ (√(∫ z, (L.restrict t z)^2 ∂μ)) _)).trans_lt ?_
  linarith

theorem energy_limit (hE : ∀ i, 0 < (P i).energy 0) (j : ℕ)
    (hg : Integrable (fun z => (g j z)^2) μ) :
    Tendsto (fun i => (P i).energy j / (P i).energy 0) atTop
      (𝓝 (∫ z, (g j z)^2 ∂μ)) := by
  have hn : 0 ≤ ∫ z, (g j z)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  simpa only [Pair.energy,div_pow,sq_sqrt hn] using (L.norm_limit hE j hg).pow 2

/-- The complete cluster formula, normalized by the first eigenvalue shift. -/
theorem shifts {z : ℕ → ℝ} (S : Spectra x y z)
    (h : ∀ i, x i 0 < y i 0) (hs : z 0 < z 1)
    (hg : ∀ j, Integrable (fun a => (g j a)^2) μ)
    (Λ : Set.range z) (J : Finset ℕ) (hJ : ∀ j, j ∈ J ↔ z j = Λ.val) :
    Tendsto (fun i => (∑ j ∈ J, (y i j - x i j))/(y i 0-x i 0)) atTop
      (𝓝 (∫ a, ∑ j ∈ J, (g j a)^2 ∂μ)) := by
  rw [integral_finsetSum J (fun j _ => hg j)]
  exact normalized_shifts P S h hs C.op_zero
    (fun j => L.energy_limit (ground_pos P S h) j (hg j)) Λ J hJ

end Polygon.Capacity.Localization
