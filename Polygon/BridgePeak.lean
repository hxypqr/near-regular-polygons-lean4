import Polygon.Hinge

/-! Positive levels of the excursion maximum have no atoms. The
coefficient of the independent midpoint variable is a tent, strictly
positive at every interior time. -/
noncomputable section
namespace Polygon.Hinge.Tent
open Filter Topology MeasureTheory Set Metric Real ProbabilityTheory

abbrev Time := Icc (0:ℝ) 1
abbrev Curve := C(Time,ℝ)

def middle : Time := ⟨1/2,by constructor <;> norm_num⟩

def weight : Curve :=
  ⟨fun t => 2 * min t.val (1-t.val),by fun_prop⟩

lemma weight_mid : weight middle = 1 := by
  change (2:ℝ) * min (1/2) (1-1/2) = 1
  norm_num

lemma weight_le (t : Time) : weight t ≤ 1 := by
  change 2 * min t.val (1-t.val) ≤ 1
  linarith [min_le_left t.val (1-t.val),min_le_right t.val (1-t.val)]

def peak (f : Curve) : ℝ := sSup (range f)

lemma attained (f : Curve) : IsGreatest (range f) (peak f) := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn ⟨middle,mem_univ _⟩
    (f.continuous.continuousOn (s := univ))
  have hg : IsGreatest (range f) (f t) :=
    ⟨mem_range_self t,by rintro _ ⟨u,rfl⟩; exact ht (mem_univ u)⟩
  rw [peak,hg.csSup_eq]
  exact hg

lemma peak_le (f g : Curve) : peak f - peak g ≤ dist f g := by
  obtain ⟨t,ht⟩ := (attained f).1
  have h := ContinuousMap.dist_apply_le_dist (f := f) (g := g) t
  rw [Real.dist_eq,ht] at h
  exact (sub_le_sub_left ((attained g).2 (mem_range_self t)) _).trans
    ((le_abs_self _).trans h)

lemma continuous_peak : Continuous peak := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
  exact ⟨peak_le f g,(peak_le g f).trans_eq (dist_comm _ _)⟩

def value (r : Curve) (v : ℝ) := peak (r + v • weight)

lemma continuous_value : Continuous (fun p : Curve × ℝ => value p.1 p.2) :=
  continuous_peak.comp (continuous_fst.add (continuous_snd.smul continuous_const))

def Pinned (r : Curve) : Prop :=
  ∀ t, weight t ≤ 0 → r t = 0

lemma strict {r : Curve} (hr : Pinned r) {v w : ℝ}
    (hv : 0 < value r v) (h : v < w) : value r v < value r w := by
  obtain ⟨t,ht⟩ := (attained (r + v • weight)).1
  change r t + v * weight t = value r v at ht
  have hp : 0 < weight t := by
    by_contra! he
    have hz := hr t he
    have hn : 0 ≤ weight t := mul_nonneg (by norm_num)
      (le_min t.property.1 (sub_nonneg.mpr t.property.2))
    rw [hz,le_antisymm he hn,mul_zero,add_zero] at ht
    exact hv.ne ht
  have hu : r t + w * weight t ≤ value r w :=
    (attained (r + w • weight)).2 (mem_range_self t)
  linarith [mul_lt_mul_of_pos_right h hp]

lemma level_subsingleton {r : Curve} (hr : Pinned r) {z : ℝ} (hz : 0 < z) :
    {v | value r v = z}.Subsingleton := by
  intro x hx y hy
  change value r x = z at hx
  change value r y = z at hy
  exact le_antisymm (le_of_not_gt fun h =>
    (strict hr (hz.trans_eq hy.symm) h).ne (hy.trans hx.symm))
    (le_of_not_gt fun h => (strict hr (hz.trans_eq hx.symm) h).ne (hx.trans hy.symm))

scoped instance curveMeas : MeasurableSpace Curve := borel Curve
scoped instance curveBorel : BorelSpace Curve := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Ω → Curve} {V : Ω → ℝ}

theorem atomless (hr : Measurable R) (hv : Measurable V) (hind : IndepFun R V μ)
    (hp : ∀ ω, Pinned (R ω)) (hV : ∀ z, μ {ω | V ω = z} = 0)
    {z : ℝ} (hz : 0 < z) : μ {ω | value (R ω) (V ω) = z} = 0 := by
  let A := {p : Curve × ℝ | value p.1 p.2 = z}
  have hA : MeasurableSet A := (isClosed_eq continuous_value continuous_const).measurableSet
  haveI : NullSingletonClass (μ.map V) := by
    refine ⟨fun y => ?_⟩
    rw [Measure.map_apply hv (measurableSet_singleton y)]
    exact hV y
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable hv.aemeasurable).mp hind
  change μ ((fun ω => (R ω,V ω)) ⁻¹' A) = 0
  rw [← Measure.map_apply (hr.prodMk hv) hA,hprod,Measure.prod_apply hA,
    lintegral_map (measurable_measure_prodMk_left hA) hr]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  exact Eventually.of_forall fun ω => (level_subsingleton (hp ω) hz).measure_zero _

omit [IsProbabilityMeasure μ] in
theorem data (hind : IndepFun R V μ)
    (hs : ∀ δ : ℝ, 0 < δ → 0 < μ.real {ω | ‖R ω‖ < δ})
    (hV : ∀ l u : ℝ, l ≤ u → μ.real (V ⁻¹' Ioc l u) =
      sqrt (2/π)*(∫ s in l..u, exp (-2*s^2))) :
    PeakData μ (fun ω => value (R ω) (V ω)) := by
  have hb (ω : Ω) := peak_bounds weight (R ω) middle (V ω) ‖R ω‖ (value (R ω) (V ω))
    weight_le weight_mid (by
      intro t
      rw [← Real.norm_eq_abs]
      exact (R ω).norm_coe_le_norm _) (by
        have he : (fun i => weight i * V ω + R ω i) = ⇑(R ω + V ω • weight) := by
          funext t
          change _ = R ω t + V ω * weight t
          ring
        rw [he]
        exact attained _)
  refine ⟨fun ω => ‖R ω‖,V,fun ω => (hb ω).1,fun ω => (hb ω).2,hs,hV,?_⟩
  intro δ l u
  have hm := hind.measure_inter_preimage_eq_mul {f : Curve | ‖f‖ < δ} (Ioc l u)
    (isOpen_lt continuous_norm continuous_const).measurableSet measurableSet_Ioc
  exact (congrArg ENNReal.toReal hm).trans ENNReal.toReal_mul

end Polygon.Hinge.Tent
