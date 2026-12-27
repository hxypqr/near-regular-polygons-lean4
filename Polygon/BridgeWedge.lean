import Polygon.BridgeAngular

/-! Extracting a one-wall bound from the positive-height formula. -/
noncomputable section
namespace Polygon.Wedge
open Real Filter Set Topology Hinge Hinge.Tent MeasureTheory

def polar (x y : ℝ) := √(x^2+y^2)
def factor (y : ℝ) := (1-exp (-(y^2)))/y^2

lemma factor_limit : Tendsto factor (𝓝[>] (0:ℝ)) (𝓝 1) := by
  refine (SideKernel.flat_limit one_pos).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  unfold factor SideKernel.scale SideKernel.flat
  rw [div_one]
  field_simp

lemma boundary_limit {x ν : ℝ} (hx : 0 < x) :
    Tendsto (fun y => constant ν * (polar x y ^ 2)^ν / x^2)
      (𝓝[>] (0:ℝ)) (𝓝 (constant ν * x^(2*(ν-1)))) := by
  have h : ContinuousAt (fun y => constant ν * (polar x y ^ 2)^ν / x^2) 0 := by
    have hu : 0 < polar x 0 := by unfold polar; positivity
    have hc : Continuous (polar x) := by unfold polar; fun_prop
    exact ((continuousAt_const.mul
      ((hc.continuousAt.pow 2).rpow_const (Or.inl (pow_ne_zero 2 hu.ne')))).div_const _)
  have he : constant ν * (polar x 0 ^ 2)^ν / x^2 = constant ν * x^(2*(ν-1)) := by
    rw [polar,zero_pow (by decide : 2 ≠ 0),add_zero,sq_sqrt (by positivity),
      show 2*(ν-1) = ((2:ℕ):ℝ)*(ν-1) by norm_num,Real.rpow_natCast_mul hx.le,
      rpow_sub (by positivity),rpow_one]
    ring
  rw [← he]
  exact h.continuousWithinAt

variable {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {D : Excursion μ (Chord.slope n) E} (P : Joint D V)

def probability (x ε : ℝ) := 1 - tail μ
    (fun ω => peak (left (Chord.slope n) (D.b ω) (P.Y ε ω))) (x/√2)

/-- Separated heat-kernel formula at time one in the wedge, divided
by the half-plane probability. The physical height is √2 times ε. -/
def Formula (ν : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ 1/2 →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), probability P x ε * (1-exp (-((√2*ε)^2))) =
      diagonal ν (polar x (√2*ε)) (arctan ((√2*ε)/x))

variable {P}

theorem Formula.small {ν η : ℝ} (h : Formula P ν) (hν : 1 < ν) (he : η ≤ 1/2) :
    SideKernel.Small D (constant ν) ν η := by
  intro x hx hx'
  have hu := hx'.trans he
  have hl : Tendsto (probability P x) (𝓝[>] (0:ℝ)) (𝓝 (1 - tail μ D.X (x/√2))) :=
    tendsto_const_nhds.sub (D.exits_limit P.meas_Y (fun ε hε ω =>
      radial_dist P.v _ P.unit (P.onSphere ε ω) ε hε.le _) (by positivity))
  have hs : Tendsto (fun ε : ℝ => √2*ε) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hd : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hd.const_mul (√2)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos (by positivity) hε
  have ht := hl.mul (factor_limit.comp hs)
  rw [mul_one] at ht
  refine le_of_tendsto_of_tendsto ht ((boundary_limit (ν := ν) hx).comp hs) ?_
  filter_upwards [h x hx hu,hs.eventually self_mem_nhdsWithin,
    hs.eventually (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/2)))] with ε hε (hy : 0 < √2*ε) (hy' : √2*ε < 1/2)
  simp only [Function.comp_apply,factor,← mul_div_assoc,hε]
  exact diagonal_bound hν hx hy (by unfold polar; positivity)
    (sqrt_le_one.mpr (by nlinarith))

end Polygon.Wedge
