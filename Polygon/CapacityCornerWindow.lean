import Polygon.StrictAverage

/-! A local boundary estimate for a Dirichlet pair. The integral on
a ball whose translate misses the interior is controlled by its area
and the Dirichlet energy. Both terms have quadratic scaling in the plane. -/

noncomputable section
namespace Polygon.Strict
open Set Real Metric MeasureTheory Filter
open scoped Topology

variable {K : Body} {u : Plane → ℝ} {c h : Plane} {r : ℝ}

lemma window_test_bound (hu : Trials.Smooth u) (hs : tsupport u ⊆ interior K.pts)
    (ho : ∀ y ∈ closedBall c r, y + h ∉ interior K.pts) (a : ℝ) :
    (∫ y in closedBall c r, 2*a * u y) ≤
      volume.real (closedBall c r) * a^2 + ‖h‖^2 * Trials.energy u := by
  let A := closedBall c r
  let D := fun y (t : ℝ) => -(2*a) * (fderiv ℝ u (y+t • h) h)
  have hc : Continuous (Function.uncurry D) := by
    have hd : Continuous (fun p : Plane × ℝ => fderiv ℝ u (p.1 + p.2 • h) h) :=
      ((hu.cd.continuous_fderiv (by simp)).comp
        (show Continuous (fun p : Plane × ℝ => p.1 + p.2 • h) by fun_prop)).clm_apply continuous_const
    exact continuous_const.mul hd
  have hi := compact_swap (μ:=volume) (ν:=volume) (isCompact_closedBall c r)
    (isCompact_Icc (a:=0) (b:=1)) hc
  have he (y) (hy : y ∈ A) : (∫ t in Icc (0:ℝ) 1, D y t) = 2*a * u y := by
    unfold D
    rw [integral_const_mul,segment_formula hu,(Trials.away (u := u)
      (fun ht => ho y hy (hs ht))).1,zero_sub,neg_mul_neg]
  have hbound (t : ℝ) : (∫ y in A, D y t) ≤ volume.real A * a^2 + ‖h‖^2 * Trials.energy u := by
    have ha : IntegrableOn (fun _ : Plane => a^2) A volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hb := (hu.energy_int.comp_add_right (t • h)).const_mul (‖h‖^2)
    have hd : IntegrableOn (fun y => D y t) A :=
      (hc.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    calc
      _ ≤ ∫ y in A, a^2 + ‖h‖^2 * ‖fderiv ℝ u (y+t • h)‖^2 := by
        apply integral_mono hd (ha.add hb.integrableOn)
        intro y
        have hm := (fderiv ℝ u (y+t • h)).le_opNorm h
        rw [Real.norm_eq_abs] at hm
        change -(2*a) * _ ≤ a^2 + ‖h‖^2 * ‖fderiv ℝ u (y+t • h)‖^2
        have hl := pow_le_pow_left₀ (abs_nonneg _) hm 2
        rw [sq_abs,mul_pow] at hl
        nlinarith [sq_nonneg (a + fderiv ℝ u (y+t • h) h)]
      _ ≤ _ := by
        rw [integral_add ha hb.integrableOn,setIntegral_const,smul_eq_mul]
        refine add_le_add le_rfl ((setIntegral_le_integral hb
          (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_)
        rw [integral_const_mul,integral_add_right_eq_self (fun y => ‖fderiv ℝ u y‖^2)]
        rfl
  have hb := integral_mono hi.integral_prod_right
    (integrableOn_const (μ:=volume) (s:=Icc (0:ℝ) 1) isCompact_Icc.measure_ne_top
      (C:=volume.real A * a^2 + ‖h‖^2 * Trials.energy u)) hbound
  change (∫ t in Icc (0:ℝ) 1, ∫ y in A, D y t) ≤
    (∫ _ in Icc (0:ℝ) 1, volume.real A * a^2 + ‖h‖^2 * Trials.energy u) at hb
  rw [← integral_integral_swap hi,setIntegral_const,Real.volume_real_Icc,
    sub_zero,max_eq_left zero_le_one,one_smul] at hb
  exact (setIntegral_congr_fun measurableSet_closedBall (fun y hy => (he y hy).symm)).trans_le hb

lemma probe_integral (u : Scalar) (c : Plane) (r : ℝ) :
    inner ℝ (probe r c) u = ∫ y in closedBall c r, u y := by
  unfold probe
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp

theorem boundary_window {z : Pair} (hz : z ∈ H0 K)
    (ho : ∀ y ∈ closedBall c r, y + h ∉ interior K.pts) (a : ℝ) :
    (∫ y in closedBall c r, 2*a * z.1 y) ≤
      volume.real (closedBall c r) * a^2 + ‖h‖^2 * ‖z.2‖^2 := by
  rw [integral_const_mul,← probe_integral]
  have hc : IsClosed {w : Pair | 2*a * inner ℝ (probe r c) w.1 ≤
      volume.real (closedBall c r) * a^2 + ‖h‖^2 * ‖w.2‖^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (tests K : Set Pair)) ?_ hc hz
  rintro _ ⟨u,hu,hs,rfl⟩
  change 2*a * inner ℝ (probe r c) (pair hu).1 ≤ _
  rw [probe_integral,← integral_const_mul,pair_energy]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (window_test_bound hu hs ho a)
  filter_upwards [ae_restrict_of_ae (scalar_mem hu).coeFn_toLp] with y hy
  exact congrArg (fun x => 2*a*x) hy

end Polygon.Strict
