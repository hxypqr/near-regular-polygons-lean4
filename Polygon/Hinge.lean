import Polygon.Four

/-! Short-time cut detection for hinges.  The argument uses the exact
third divided difference of the truncated square; smoothing is unnecessary. -/

noncomputable section
namespace Polygon
namespace Hinge

open Four Filter Real MeasureTheory
open scoped Topology

/-- Contribution of a single realization y=hX to the defect K_a. -/
def piece (a y x : ℝ) := a^2/2 - (max (a-x*y) 0)^2/2

private theorem continuation (a y x : ℝ) (hx : x*y ≤ a) :
    piece a y x = 0 + (a*y)*x + (-(y^2)/2)*x^2 := by
  unfold piece
  rw [max_eq_left (sub_nonneg.mpr hx)]
  ring

theorem last_node {e a y : ℝ} (he : e < 1/2) (hy : 0 ≤ y) (ha : (3/4)*y ≤ a) :
    bracket e (piece a y) = d₄ e * (max (y-a) 0)^2/2 := by
  have hq := bracket_poly he 0 (a*y) (-(y^2)/2)
  unfold bracket at *
  rw [continuation a y e (by nlinarith),continuation a y (1/2) (by linarith),
    continuation a y (3/4) ha]
  unfold piece
  rcases le_total y a with h|h
  · rw [max_eq_right (by linarith : y-a ≤ 0),max_eq_left (by linarith : 0 ≤ a-1*y)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ y-a),max_eq_right (by linarith : a-1*y ≤ 0)]
    linarith

private theorem coeff_cmp {e : ℝ} (he : e < 1/2) :
    d₂ e ≤ -d₁ e * (3-4*e)^2 := by
  have h₁ : 0 < 1-e*2 := by linarith
  have h₂ : 0 < 3-e*4 := by linarith
  have h₃ : 0 < 1-e := by linarith
  unfold d₁ d₂
  rw [show 1/2-e = (1-e*2)/2 by ring,show 3/4-e = (3-e*4)/4 by ring]
  field_simp
  nlinarith

/-- Global sign, including breakpoints between the two interior nodes. -/
theorem nonneg {e a y : ℝ} (he : e < 1/2) (hy : 0 ≤ y) :
    0 ≤ bracket e (piece a y) := by
  have hs := signs he
  by_cases ha : (3/4)*y ≤ a
  · rw [last_node he hy ha]
    exact div_nonneg (mul_nonneg hs.2.2.2.le (sq_nonneg _)) (by norm_num)
  have h := bracket_poly he (a^2/2) 0 0
  unfold bracket at *
  simp only [zero_mul,add_zero] at h
  unfold piece
  rw [max_eq_right (by linarith : a-3/4*y ≤ 0),max_eq_right (by linarith : a-1*y ≤ 0)]
  have hcmp : d₂ e * (max (a-1/2*y) 0)^2 ≤
      -d₁ e * (max (a-e*y) 0)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (coeff_cmp he) (sq_nonneg _))
    rw [mul_assoc,← mul_pow]
    have hp : 0 ≤ 3-4*e := by linarith
    apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr hs.1.le)
    apply pow_le_pow_left₀ (mul_nonneg hp (le_max_right ..)) _ 2
    rcases le_total (a-1/2*y) 0 with h₁|h₁
    · rw [max_eq_right h₁,mul_zero]
      exact le_max_right ..
    · rw [max_eq_left h₁]
      apply le_trans _ (le_max_left ..)
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2-e) (by linarith : 0 ≤ 3/4*y-a)]
  linarith only [h,hcmp]

theorem band {e a y : ℝ} (he : e < 1/2) (ha : 0 ≤ a)
    (hl : 1.01*a < y) (hu : y < 1.03*a) :
    d₄ e / 2 * (0.01:ℝ)^2 * a^2 ≤ bracket e (piece a y) := by
  rw [last_node he (by linarith) (by linarith),max_eq_left (by linarith : 0 ≤ y-a)]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 0.01*a) (show 0.01*a ≤ y-a by linarith) 2
  linarith [mul_le_mul_of_nonneg_left h (signs he).2.2.2.le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

def K (μ : Measure Ω) (X : Ω → ℝ) (a h x : ℝ) :=
  ∫ z, piece a (h*X z) x ∂μ

theorem integrable_piece (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z)
    {a h x : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    Integrable (fun z => piece a (h*X z) x) μ := by
  refine (integrable_const (a^2/2)).mono' (by unfold piece; fun_prop) ?_
  refine Eventually.of_forall fun z => ?_
  have h₁ : 0 ≤ max (a-x*(h*X z)) 0 := le_max_right ..
  have h₂ : max (a-x*(h*X z)) 0 ≤ a :=
    max_le (sub_le_self _ (mul_nonneg hx (mul_nonneg hh (h0 z)))) ha
  unfold piece
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [pow_le_pow_left₀ h₁ h₂ 2]

omit [IsProbabilityMeasure μ] in
theorem bracket_integral {e : ℝ} (F : Ω → ℝ → ℝ)
    (hi : AtNodes e (fun x => Integrable (fun z => F z x) μ)) :
    Integrable (fun z => bracket e (F z)) μ ∧
    bracket e (fun x => ∫ z, F z x ∂μ) = ∫ z, bracket e (F z) ∂μ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
  unfold bracket
  refine ⟨(((h₁.const_mul _).add (h₂.const_mul _)).add (h₃.const_mul _)).add (h₄.const_mul _),?_⟩
  rw [integral_add,integral_add,integral_add]
  · simp only [integral_const_mul]
  · exact h₁.const_mul _
  · exact h₂.const_mul _
  · exact (h₁.const_mul _).add (h₂.const_mul _)
  · exact h₃.const_mul _
  · exact ((h₁.const_mul _).add (h₂.const_mul _)).add (h₃.const_mul _)
  · exact h₄.const_mul _

theorem K_integral (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z)
    {e a h : ℝ} (h₀ : 0 < e) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    Integrable (fun z => bracket e (piece a (h*X z))) μ ∧
    bracket e (K μ X a h) = ∫ z, bracket e (piece a (h*X z)) ∂μ := by
  exact bracket_integral (fun z => piece a (h*X z))
    ⟨integrable_piece hX h0 ha hh h₀.le,
     integrable_piece hX h0 ha hh (by norm_num : (0:ℝ) ≤ 1/2),
     integrable_piece hX h0 ha hh (by norm_num : (0:ℝ) ≤ 3/4),
     integrable_piece hX h0 ha hh zero_le_one⟩

theorem K_nonneg (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z)
    {e a h : ℝ} (h₀ : 0 < e) (he : e < 1/2) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    0 ≤ bracket e (K μ X a h) := by
  rw [(K_integral hX h0 h₀ ha hh).2]
  exact integral_nonneg fun z => nonneg he (mul_nonneg hh (h0 z))

theorem K_band (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z)
    {e a h : ℝ} (h₀ : 0 < e) (he : e < 1/2) (ha : 0 ≤ a) (hh : 0 < h) :
    d₄ e / 2 * (0.01:ℝ)^2 * a^2 *
      μ.real (X ⁻¹' Set.Ioo (1.01*(a/h)) (1.03*(a/h))) ≤ bracket e (K μ X a h) := by
  let S := X ⁻¹' Set.Ioo (1.01*(a/h)) (1.03*(a/h))
  let v := d₄ e / 2 * (0.01:ℝ)^2 * a^2
  have hs : MeasurableSet S := hX measurableSet_Ioo
  obtain ⟨hj,hk⟩ := K_integral (μ := μ) hX h0 h₀ ha hh.le
  rw [hk]
  calc
    _ = ∫ z, S.indicator (fun _ => v) z ∂μ := by
      rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      refine integral_mono ((integrable_const _).indicator hs) hj fun z => ?_
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        obtain ⟨hl,hu⟩ := (show X z ∈ Set.Ioo _ _ from hz)
        rw [← mul_div_assoc] at hl hu
        exact band he ha ((div_lt_iff₀' hh).mp hl) ((lt_div_iff₀' hh).mp hu)
      · rw [Set.indicator_of_notMem hz]
        exact nonneg he (mul_nonneg hh.le (h0 z))

/-- Small-ball estimate used in the four-time lemma. -/
def BandLower (μ : Measure Ω) (X : Ω → ℝ) (ε c : ℝ) : Prop :=
  ∀ z : ℝ, ε ≤ z →
    c * exp (-2*(1.03:ℝ)^2*z^2) ≤ μ.real (X ⁻¹' Set.Ioo (1.01*z) (1.03*z))

theorem K_lower (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z)
    {e a T ε c : ℝ} (h₀ : 0 < e) (he : e < 1/2) (hε : 0 < ε)
    (hc : 0 < c) (hprob : BandLower μ X ε c)
    (hT : 0 < T) (ha : ε*sqrt (2*T) ≤ a) (ha' : a ≤ 1/2) :
    (d₄ e * (0.01:ℝ)^2 * ε^2 * c)*T*exp (-0.265225/T) ≤
      bracket e (K μ X a (sqrt (2*T))) := by
  have h : 0 < sqrt (2*T) := by positivity
  have h₁ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h₂ : 2*ε^2*T ≤ a^2 := by
    have hh := pow_le_pow_left₀ (by positivity) ha 2
    rw [mul_pow,sq_sqrt (by positivity)] at hh
    linarith
  have h₃ : exp (-0.265225/T) ≤ exp (-2*1.03^2 * (a/sqrt (2*T))^2) := by
    rw [exp_le_exp,div_pow,sq_sqrt (by positivity),← mul_div_assoc,div_le_div_iff₀ hT
      (by positivity)]
    have hu : a^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ h₁.le ha' 2
    nlinarith [mul_le_mul_of_nonneg_right hu hT.le]
  have h₄ := (mul_le_mul_of_nonneg_left h₃ hc.le).trans (hprob _ ((le_div_iff₀ h).mpr ha))
  have hd := (signs he).2.2.2
  apply le_trans _ (K_band hX h0 h₀ he h₁.le h)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ d₄ e / 2 * (0.01:ℝ)^2)) h₄
    (by positivity) (by positivity))

/-- Normalization of the large hinges. The hypothesis is the two-defect
expansion after extension of K₁ and L₁. Only the four values are needed. -/
def LargeJet (μ : Measure Ω) (X : Ω → ℝ) (e a T C M : ℝ) (v : ℝ → ℝ) : Prop :=
  ∃ N A B D : ℝ, 0 < N ∧ N ≤ M ∧ AtNodes e (fun x =>
    |(N*v x + K μ X a (sqrt (2*T)) x + K μ X (1-a) (sqrt (2*T)) x) -
      (A+B*x+D*x^2)| ≤ C * exp (-0.32/T))

theorem large_hinges (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z)
    {e ε c C M : ℝ} (h₀ : 0 < e) (he : e < 1/2) (hε : 0 < ε)
    (hc : 0 < c) (hprob : BandLower μ X ε c) (hC : 0 ≤ C) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ (a : ℝ) (v : ℝ → ℝ),
      ε*sqrt (2*T) ≤ a → a ≤ 1/2 → LargeJet μ X e a T C M v →
      bracket e v ≤ -exp (-0.28/T) := by
  have hd := (signs he).2.2.2
  have hgap := exp_gap_mul (by norm_num : (0.265225:ℝ) < 0.28) (M + mass e*C)
    (show 0 < d₄ e * (0.01:ℝ)^2 * ε^2 * c by positivity)
  filter_upwards [hgap,self_mem_nhdsWithin] with T hg (hT : 0 < T)
  intro a v ha ha' hv
  obtain ⟨N,A,B,D,hN,hM,hj⟩ := hv
  let H := fun x => N*v x + K μ X a (sqrt (2*T)) x + K μ X (1-a) (sqrt (2*T)) x
  have hj' := jet_bound he H A B D _ hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  unfold H at hj'
  rw [bracket_add,bracket_add,bracket_mul] at hj'
  have hl := K_lower hX h0 h₀ he hε hc hprob hT ha ha'
  have hl' := K_nonneg (μ := μ) (a := 1-a) (h := sqrt (2*T)) hX h0 h₀ he
    (by linarith) (by positivity)
  have he' : exp (-0.32/T) ≤ exp (-0.28/T) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) hT.le)
  have hu := mul_le_mul_of_nonneg_left he' (mul_nonneg (mass_nonneg e) hC)
  apply (mul_le_mul_iff_right₀ hN).mp
  linarith only [hu,hg,hl,hl',(abs_le.mp hj').2,
    mul_le_mul_of_nonneg_right hM (exp_pos (-0.28/T)).le]

private theorem integral_triangle (a t : ℝ) (ht : 0 ≤ t) :
    ∫ s in Set.Ioc 0 t, (a-s) = a*t - t^2/2 := by
  rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_sub (f := fun _ => a) (g := fun x => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

private theorem piece_eq (a y c : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    piece a y c = ∫ s in Set.Ioc 0 a, (Set.Iic (c*y)).indicator (fun s => a-s) s := by
  rw [setIntegral_indicator measurableSet_Iic,
    show Set.Ioc 0 a ∩ Set.Iic (c*y) = Set.Ioc 0 (min a (c*y)) by
      ext z; simp,
    integral_triangle _ _ (le_min ha (by positivity))]
  unfold piece
  rcases le_total a (c*y) with h|h
  · rw [min_eq_left h,max_eq_right (by linarith : a-c*y ≤ 0)]
    ring
  · rw [min_eq_right h,max_eq_left (by linarith : 0 ≤ a-c*y)]
    ring

/-- Fubini gives exactly the paper's tail-integral representation of K. -/
theorem K_tail (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z) {a h c : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (hc : 0 < c) :
    K μ X a h c = ∫ s in Set.Ioc 0 a,
      (a-s) * μ.real {z | s/(c*h) ≤ X z} := by
  let F := fun s (z : Ω) => (Set.Iic (c*(h*X z))).indicator (fun t => a-t) s
  let ν := volume.restrict (Set.Ioc (0:ℝ) a)
  haveI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    have hm : Measurable (Function.uncurry F) := by
      have he : Function.uncurry F =
          {y : ℝ × Ω | y.1 ≤ c*(h*X y.2)}.indicator (fun y => a-y.1) := by
        funext y
        simp [Function.uncurry,F,Set.indicator]
      rw [he]
      exact (by fun_prop : Measurable (fun y : ℝ × Ω => a-y.1)).indicator
        (measurableSet_le (by fun_prop) (by fun_prop))
    refine (integrable_const a).mono' hm.aestronglyMeasurable ?_
    have hx : ∀ᵐ y : ℝ × Ω ∂ν.prod μ, y.1 ∈ Set.Ioc (0:ℝ) a :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hx] with y hy
    obtain ⟨hl,hu⟩ := hy
    simp only [F,Function.uncurry,Set.indicator,Real.norm_eq_abs]
    split <;> rw [abs_le] <;> constructor <;> linarith
  have he (s : ℝ) : (a-s) * μ.real {z | s/(c*h) ≤ X z} = ∫ z, F s z ∂μ := by
    have hm : MeasurableSet {z | s/(c*h) ≤ X z} := measurableSet_le measurable_const hX
    have he' : F s = {z | s/(c*h) ≤ X z}.indicator (fun _ => a-s) := by
      funext z
      simp [F,Set.indicator,div_le_iff₀' (mul_pos hc hh),mul_assoc]
    rw [he',integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
  simp_rw [he]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact piece_eq a (h*X z) c ha (mul_nonneg hh.le (h0 z)) hc.le

/-- Tail of the nonnegative bridge statistic. -/
def tail (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) := μ.real {z | s ≤ X z}

theorem tail_anti (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    Antitone (tail μ X) := fun _ _ h => measureReal_mono (fun _ hz => le_trans h hz)

def TailUpper (μ : Measure Ω) (X : Ω → ℝ) (C : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → tail μ X s ≤ C * exp (-s^2)

private def linearTail (D : ℝ → ℝ) (a u s : ℝ) := (s-(1-a))*D (s/u)

private theorem tail_bound {D : ℝ → ℝ} {a C T x s : ℝ} (hD : ∀ t, 0 ≤ D t)
    (h : ∀ t : ℝ, 0 < t → D t ≤ C * exp (-t^2)) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hT : 0 < T) (hT' : T ≤ 0.09)
    (hx : 0 < x) (hx' : x ≤ 1) (hs : 1 ≤ s) :
    0 ≤ linearTail D a (x*sqrt (2*T)) s ∧
    linearTail D a (x*sqrt (2*T)) s ≤ C*exp (-0.32/T)*exp (-s) := by
  have hs' : 0 < s := by linarith
  have h₁ : x*sqrt (2*T) ≤ sqrt (2*T) :=
    mul_le_of_le_one_left (sqrt_nonneg _) hx'
  have h₂ : s / sqrt (2*T) ≤ s / (x*sqrt (2*T)) :=
    div_le_div_of_nonneg_left hs'.le (by positivity) h₁
  have h₃ : -(s / (x*sqrt (2*T)))^2 ≤ -0.32/T - 2*s := by
    apply le_trans (neg_le_neg (pow_le_pow_left₀ (by positivity) h₂ 2))
    rw [div_pow,sq_sqrt (by positivity), ← neg_div]
    have h₄ : 0.32 + (2*s)*T ≤ s^2/2 := by
      nlinarith [mul_le_mul_of_nonneg_left hT' hs'.le]
    field_simp
    linarith
  unfold linearTail
  refine ⟨mul_nonneg (by linarith) (hD _),?_⟩
  have h₄ : s-(1-a) ≤ exp s := by linarith [Real.add_one_le_exp s]
  apply le_trans (mul_le_mul h₄ ((h _ (by positivity)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₃) hC)) (hD _) (exp_pos _).le)
  rw [mul_left_comm,← exp_add,show s+(-0.32/T-2*s) = -0.32/T + -s by ring,exp_add,mul_assoc]

private theorem anti_scale {D : ℝ → ℝ} (ha : Antitone D) {u : ℝ} (hu : 0 < u) :
    Antitone (fun s => D (s/u)) := fun _ _ h => ha (div_le_div_of_nonneg_right h hu.le)

private theorem linearTail_int {D : ℝ → ℝ} (ha : Antitone D) {u : ℝ} (hu : 0 < u)
    (a b c : ℝ) : IntervalIntegrable (linearTail D a u) volume b c :=
  (anti_scale ha hu).intervalIntegrable.continuousOn_mul (by fun_prop)

private theorem tail_remainder {D : ℝ → ℝ} {a C T x L : ℝ} (hD : ∀ t, 0 ≤ D t)
    (hm : Antitone D) (h : ∀ t : ℝ, 0 < t → D t ≤ C * exp (-t^2)) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hT : 0 < T) (hT' : T ≤ 0.09)
    (hx : 0 < x) (hx' : x ≤ 1) (hL : 1 ≤ L) :
    |∫ s in (1:ℝ)..L, linearTail D a (x*sqrt (2*T)) s| ≤ C * exp (-0.32/T) := by
  have hb (s : ℝ) (hs : s ∈ Set.Icc 1 L) := tail_bound hD h hC ha ha' hT hT' hx hx' hs.1
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hL (fun s hs => (hb s hs).1))]
  apply le_trans (intervalIntegral.integral_mono_on hL
    (linearTail_int hm (by positivity) _ _ _)
    (show IntervalIntegrable (fun s => C*exp (-0.32/T)*exp (-s)) volume 1 L from
      Continuous.intervalIntegrable (by fun_prop) ..) (fun s hs => (hb s hs).2))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg exp,integral_exp]
  apply mul_le_of_le_one_right (by positivity)
  linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1:ℝ) ≤ 0),exp_pos (-L)]

private theorem linearTail_scale {D : ℝ → ℝ} (hm : Antitone D) {u : ℝ} (hu : 0 < u)
    (a L : ℝ) :
    ∫ s in (0:ℝ)..u*L, linearTail D a u s =
      u^2 * (∫ s in (0:ℝ)..L, s * D s) - u*(1-a) * (∫ s in (0:ℝ)..L, D s) := by
  let F := fun s => u*(s*D s) - (1-a)*D s
  have hs (s : ℝ) : linearTail D a u s = F (s/u) := by
    unfold linearTail F
    field_simp
  have h₁ : IntervalIntegrable (fun s => s*D s) volume 0 L :=
    hm.intervalIntegrable.continuousOn_mul (by fun_prop)
  simp_rw [hs]
  rw [intervalIntegral.integral_comp_div F hu.ne',zero_div,mul_div_cancel_left₀ L hu.ne',
    smul_eq_mul]
  unfold F
  rw [intervalIntegral.integral_sub (h₁.const_mul _) (hm.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

private theorem reflected (D : ℝ → ℝ) (hm : Antitone D) {u : ℝ} (hu : 0 < u)
    (a : ℝ) :
    (∫ s in (0:ℝ)..a, (a-s)*D ((1-s)/u)) =
      (∫ s in (0:ℝ)..(1-a), (1-a-s)*D (s/u)) +
      (∫ s in (0:ℝ)..1, linearTail D a u s) := by
  have he (s : ℝ) : (a-s)*D ((1-s)/u) = linearTail D a u (1-s) := by
    unfold linearTail
    ring
  have hf (s : ℝ) : (1-a-s)*D (s/u) = -linearTail D a u s := by
    unfold linearTail
    ring
  simp_rw [he,hf]
  rw [intervalIntegral.integral_comp_sub_left (linearTail D a u),sub_zero,
    intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add_adjacent_intervals (linearTail_int hm hu a 0 (1-a))
      (linearTail_int hm hu a (1-a) 1)]
  ring

private theorem integrate_defects {D H : ℝ → ℝ} (hm : Antitone D) {u a R : ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hR : 0 ≤ R)
    (hi : IntervalIntegrable H volume 0 a)
    (h : ∀ s : ℝ, 0 < s → s < 1 →
      |H s - (1 - D (s/u) - D ((1-s)/u))| ≤ R) :
    |(∫ s in (0:ℝ)..a, (a-s) * H s) -
      (a^2/2 - (∫ s in (0:ℝ)..a, (a-s) * D (s/u)) -
      (∫ s in (0:ℝ)..a, (a-s) * D ((1-s)/u)))| ≤ R := by
  have h₁ : IntervalIntegrable (fun s => a-s) volume 0 a :=
    Continuous.intervalIntegrable (by fun_prop) ..
  have h₂ : IntervalIntegrable (fun s => (a-s) * D (s/u)) volume 0 a :=
    (anti_scale hm hu).intervalIntegrable.continuousOn_mul (by fun_prop)
  have hmono : Monotone (fun s => D ((1-s)/u)) :=
    fun s t hst => hm (div_le_div_of_nonneg_right (by linarith) hu.le)
  have h₃ : IntervalIntegrable (fun s => (a-s) * D ((1-s)/u)) volume 0 a :=
    hmono.intervalIntegrable.continuousOn_mul (by fun_prop)
  have h₄ : IntervalIntegrable (fun s => (a-s) * H s) volume 0 a :=
    hi.continuousOn_mul (by fun_prop)
  have he : (∫ s in (0:ℝ)..a, (a-s)) = a^2/2 := by
    rw [intervalIntegral.integral_of_le ha, integral_triangle _ _ ha]
    ring
  rw [← he,← intervalIntegral.integral_sub h₁ h₂,
    ← intervalIntegral.integral_sub (h₁.sub h₂) h₃,
    ← intervalIntegral.integral_sub h₄ ((h₁.sub h₂).sub h₃),← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) ?_)
  · rw [sub_zero,abs_of_nonneg ha]
    exact mul_le_of_le_one_right hR (by linarith)
  intro s hs
  rw [Set.uIoc_of_le ha] at hs
  obtain ⟨hs,hs'⟩ := hs
  rw [show (a-s)*H s - ((a-s-(a-s)*D (s/u)) - (a-s)*D ((1-s)/u)) =
      (a-s)*(H s - (1-D (s/u)-D ((1-s)/u))) by ring,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs')]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (h s hs (by linarith))

/-- The two-neighbor approximation for the side kernel H(t,s) =
4πt times the weighted heat kernel. -/
def TwoDefects (D H : ℝ → ℝ) (C t : ℝ) : Prop :=
  (∀ a, 0 ≤ a → a ≤ 1/2 → IntervalIntegrable H volume 0 a) ∧
  ∀ s : ℝ, 0 < s → s < 1 →
    |H s - (1-D (s/sqrt (2*t))-D ((1-s)/sqrt (2*t)))| ≤ C*exp (-0.35/t)

def hingeIntegral (H : ℝ → ℝ → ℝ) (a N t : ℝ) :=
  (∫ s in (0:ℝ)..a, (a-s)*H t s) / N

private theorem jet_point (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z)
    {a C E T x L : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : TailUpper μ X C)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hT : 0 < T) (hT' : T ≤ 0.09)
    (hx : 0 < x) (hx' : x ≤ 1) (hL : 1 ≤ x*sqrt (2*T)*L)
    (H : ℝ → ℝ) (hi : TwoDefects (tail μ X) H E (x^2*T)) :
    |((∫ s in (0:ℝ)..a, (a-s)*H s) +
       K μ X a (sqrt (2*T)) x + K μ X (1-a) (sqrt (2*T)) x) -
      (a^2/2 + (sqrt (2*T)*(1-a)*(∫ s in (0:ℝ)..L, tail μ X s))*x +
       (-(sqrt (2*T))^2*(∫ s in (0:ℝ)..L, s*tail μ X s))*x^2)| ≤ (C+E)*exp (-0.32/T) := by
  let u := x*sqrt (2*T)
  have hu : 0 < u := by unfold u; positivity
  have hs : sqrt (2*(x^2*T)) = u := by
    rw [show 2*(x^2*T) = x^2*(2*T) by ring,sqrt_mul (by positivity),sqrt_sq hx.le]
  have hm := tail_anti μ X
  have hi' := hi.2
  rw [hs] at hi'
  have hv := integrate_defects hm hu ha ha' (by positivity) (hi.1 _ ha ha') hi'
  rw [reflected _ hm hu a] at hv
  have he₁ : E * exp (-0.35/(x^2*T)) ≤ E * exp (-0.32/T) := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hE
    rw [div_le_div_iff₀ (by positivity) hT]
    linarith [mul_le_of_le_one_left hT.le (pow_le_one₀ (n := 2) hx.le hx')]
  have hr := tail_remainder (D := tail μ X) (fun _ => measureReal_nonneg)
    hm hD hC ha ha' hT hT' hx hx' hL
  have hp := intervalIntegral.integral_add_adjacent_intervals
    (linearTail_int hm hu a 0 1) (linearTail_int hm hu a 1 (u*L))
  rw [linearTail_scale hm hu] at hp
  have hk (r : ℝ) (hr : 0 ≤ r) : K μ X r (sqrt (2*T)) x =
      ∫ s in (0:ℝ)..r, (r-s)*tail μ X (s/u) := by
    rw [K_tail hX h0 hr (by positivity) hx,intervalIntegral.integral_of_le hr]
    rfl
  rw [hk a ha,hk (1-a) (by linarith)]
  change |∫ s in (1:ℝ)..u*L, linearTail (tail μ X) a u s| ≤ C*exp (-0.32/T) at hr
  unfold u at *
  rw [abs_le] at hv hr ⊢
  constructor <;> linarith only [hv,hr,hp,he₁]

/-- A common finite rescaled cutoff L avoids taking an improper limit.
For all four x the endpoint x√(2T)L is at least 1, and substitution makes
the extended integral quadratic in x. -/
theorem largeJet_of_defects (hX : Measurable X) (h0 : ∀ z, 0 ≤ X z)
    {e a C E M N T : ℝ} (h₀ : 0 < e) (he : e < 1/2)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : TailUpper μ X C)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hT : 0 < T) (hT' : T ≤ 0.09)
    (H : ℝ → ℝ → ℝ) (hi : AtNodes e (fun x =>
      TwoDefects (tail μ X) (H (x^2*T)) E (x^2*T)))
    (hN : 0 < N) (hM : N ≤ M) :
    LargeJet μ X e a T (C+E) M (fun x => hingeIntegral H a N (x^2*T)) := by
  let L := (e*sqrt (2*T))⁻¹
  let B := sqrt (2*T)*(1-a)*(∫ s in (0:ℝ)..L, tail μ X s)
  let D := -(sqrt (2*T))^2*(∫ s in (0:ℝ)..L, s*tail μ X s)
  refine ⟨N,a^2/2,B,D,hN,hM,?_⟩
  have aux (x : ℝ) (hx : e ≤ x) (hx' : x ≤ 1)
      (hh : TwoDefects (tail μ X) (H (x^2*T)) E (x^2*T)) :
      |N*hingeIntegral H a N (x^2*T) +
        K μ X a (sqrt (2*T)) x + K μ X (1-a) (sqrt (2*T)) x -
        (a^2/2+B*x+D*x^2)| ≤ (C+E)*exp (-0.32/T) := by
    have hl : 1 ≤ x*sqrt (2*T)*L := by
      unfold L
      rw [← div_eq_mul_inv,one_le_div (by positivity)]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    rw [hingeIntegral,mul_div_cancel₀ _ hN.ne']
    exact jet_point hX h0 hC hE hD ha ha' hT hT' (h₀.trans_le hx) hx' hl _ hh
  exact ⟨aux _ le_rfl (by linarith) hi.1,aux _ he.le (by norm_num) hi.2.1,
    aux _ (by linarith) (by norm_num) hi.2.2.1,aux _ (by linarith) le_rfl hi.2.2.2⟩

/-- Only the first node needs a lower bound. The negative third weight
allows us to discard its nonnegative value. -/
def VertexBounds (e b₀ b₁ ν T : ℝ) (v : ℝ → ℝ) : Prop :=
  AtNodes e (fun x => b₀*(x^2*T)^(1-ν) ≤ v x ∧ v x ≤ b₁*(x^2*T)^(1-ν))

theorem vertex_node {b₀ b₁ ν : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hν : 1 < ν) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1/2 ∧ ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ v : ℝ → ℝ,
      VertexBounds e b₀ b₁ ν T v → bracket e v ≤ -exp (-0.28/T) := by
  let M := b₁*((1/2:ℝ)^2)^(1-ν)
  have hlim := (tendsto_rpow_atTop (show 0 < 2*(ν-1) by linarith)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hlim' := hlim.const_mul_atTop hb₀
  have hx : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1/4 ∧
      1 + 48*M ≤ b₀*(e^2)^(1-ν) := by
    filter_upwards [hlim'.eventually (eventually_ge_atTop (1 + 48*M)),
      self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with e he (h₀ : 0 < e) h
    refine ⟨h₀,h,?_⟩
    change 1 + 48*M ≤ b₀*(e⁻¹)^(2*(ν-1)) at he
    rw [Real.inv_rpow h₀.le,← Real.rpow_neg h₀.le,show -(2*(ν-1)) = ((2:ℕ):ℝ)*(1-ν)
      by push_cast;ring,Real.rpow_natCast_mul h₀.le] at he
    exact he
  filter_upwards [hx] with e hsmall
  obtain ⟨h₀,he,hh⟩ := hsmall
  have he' : e < 1/2 := by linarith
  refine ⟨h₀,he',?_⟩
  intro T hT hT' v hv
  obtain ⟨hv₁,hv₂,hv₃,hv₄⟩ := hv
  have h₁ : d₁ e ≤ -1 := by
    have hden : 0 < (1/2-e)*(3/4-e)*(1-e) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    unfold d₁
    rw [div_le_iff₀ hden]
    have hb : (1/2-e)*(3/4-e)*(1-e) ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (by linarith) (by linarith) (by linarith))
        (by linarith) (by linarith)
    linarith
  have h₂ : d₂ e ≤ 32 := by
    rw [d₂,div_le_iff₀ (by linarith)]
    linarith
  have h₄ : d₄ e ≤ 16 := by
    rw [d₄,div_le_iff₀ (by linarith)]
    linarith
  have hs := signs he'
  have hbig : (1+48*M)*T^(1-ν) ≤ v e := by
    apply le_trans _ hv₁.1
    rw [Real.mul_rpow (by positivity) hT.le,← mul_assoc b₀]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have ha := (mul_le_mul_of_nonpos_left hbig hs.1.le).trans
    (mul_le_mul_of_nonneg_right h₁ (by unfold M;positivity))
  have hb : d₂ e * v (1/2) ≤ 32*(M*T^(1-ν)) := by
    apply le_trans (mul_le_mul_of_nonneg_left hv₂.2 hs.2.1.le)
    rw [Real.mul_rpow (by positivity) hT.le,← mul_assoc b₁]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have hc := mul_nonpos_of_nonpos_of_nonneg hs.2.2.1.le
    (le_trans (by positivity) hv₃.1)
  have hd : d₄ e * v 1 ≤ 16*(M*T^(1-ν)) := by
    apply le_trans (mul_le_mul_of_nonneg_left hv₄.2 hs.2.2.2.le)
    rw [Real.mul_rpow (by positivity) hT.le,← mul_assoc b₁]
    exact mul_le_mul h₄ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by norm_num)
        (by norm_num : (1/2:ℝ)^2 ≤ 1^2) (by linarith)) hb₁.le) (by positivity))
      (by positivity) (by norm_num)
  have hu : exp (-0.28/T) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) hT.le)
  have hl : 1 ≤ T^(1-ν) := by
    simpa using rpow_le_rpow_of_nonpos hT hT' (by linarith : 1-ν ≤ 0)
  unfold bracket
  linarith only [ha,hb,hc,hd,hu,hl]

/-- Pass from a uniform bound on extreme cuts to their probability mixture. -/
theorem mixture {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {e T : ℝ} (F : Θ → ℝ → ℝ)
    (hi : AtNodes e (fun x => Integrable (fun z => F z x) ν))
    (ht : ∀ᵐ z ∂ν, bracket e (F z) ≤ -exp (-0.28/T)) :
    bracket e (fun x => ∫ z, F z x ∂ν) ≤ -exp (-0.28/T) := by
  obtain ⟨h₁,h₂⟩ := bracket_integral F hi
  rw [h₂]
  simpa using integral_mono_ae h₁ (integrable_const _) ht

/-- Any probability measure supported near the vertex inherits the
pointwise bounds at each of the four times. -/
theorem vertex_integral {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {e b₀ b₁ r T : ℝ} (F : Θ → ℝ → ℝ)
    (hi : AtNodes e (fun x => Integrable (fun z => F z x) ν))
    (ht : ∀ᵐ z ∂ν, VertexBounds e b₀ b₁ r T (F z)) :
    VertexBounds e b₀ b₁ r T (fun x => ∫ z, F z x ∂ν) := by
  have haux (x : ℝ) (hx : Integrable (fun z => F z x) ν)
      (hh : ∀ z, VertexBounds e b₀ b₁ r T (F z) →
        b₀*(x^2*T)^(1-r) ≤ F z x ∧ F z x ≤ b₁*(x^2*T)^(1-r)) :
      b₀*(x^2*T)^(1-r) ≤ (∫ z, F z x ∂ν) ∧ (∫ z, F z x ∂ν) ≤ b₁*(x^2*T)^(1-r) := by
    constructor
    · simpa using integral_mono_ae (integrable_const _) hx (ht.mono fun z hz => (hh z hz).1)
    · simpa using integral_mono_ae hx (integrable_const _) (ht.mono fun z hz => (hh z hz).2)
  exact ⟨haux _ hi.1 (fun _ h => h.1),haux _ hi.2.1 (fun _ h => h.2.1),
    haux _ hi.2.2.1 (fun _ h => h.2.2.1),haux _ hi.2.2.2 (fun _ h => h.2.2.2)⟩

/-- Analytical bridge data: V is the negative midpoint of a one-dimensional
bridge, U controls the independent residuals.  The law and independence
are only needed on the indicated rectangles. -/
def PeakData (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ U V : Ω → ℝ,
    (∀ z, V z - U z ≤ X z) ∧ (∀ z, 0 ≤ V z → X z ≤ V z + U z) ∧
    (∀ δ : ℝ, 0 < δ → 0 < μ.real {z | U z < δ}) ∧
    (∀ l u : ℝ, l ≤ u → μ.real (V ⁻¹' Set.Ioc l u) =
      sqrt (2/π)*(∫ s in l..u, exp (-2*s^2))) ∧
    ∀ δ l u : ℝ, μ.real ({z | U z < δ} ∩ (V ⁻¹' Set.Ioc l u)) =
      μ.real {z | U z < δ} * μ.real (V ⁻¹' Set.Ioc l u)

/-- Pathwise bounds from an independent remainder of size U and a
tent-shaped midpoint coefficient w with values in [0,1]. -/
theorem peak_bounds {ι : Type*} (w r : ι → ℝ) (mid : ι) (V U X : ℝ)
    (hw : ∀ i, w i ≤ 1) (hm : w mid = 1) (hr : ∀ i, |r i| ≤ U)
    (hx : IsGreatest (Set.range fun i => w i * V + r i) X) :
    V-U ≤ X ∧ (0 ≤ V → X ≤ V+U) := by
  constructor
  · have h := hx.2 (Set.mem_range_self mid)
    rw [hm] at h
    linarith [(abs_le.mp (hr mid)).1]
  · intro hV
    obtain ⟨i,hi⟩ := hx.1
    rw [← hi]
    exact add_le_add (mul_le_of_le_one_left hV (hw i)) (abs_le.mp (hr i)).2

theorem band_of_peak (hp : PeakData μ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ BandLower μ X ε c := by
  obtain ⟨U,V,h₁,h₂,hs,hl,hi⟩ := hp
  let G := {z | U z < 0.004*ε}
  have hg : 0 < μ.real G := hs _ (by positivity)
  have hπ := Real.pi_pos
  refine ⟨μ.real G * sqrt (2/π) * (0.01*ε), by positivity,?_⟩
  intro t ht
  have ht' : 0 < t := hε.trans_le ht
  let L : ℝ := 1.015*t
  let R : ℝ := 1.025*t
  have hlr : L ≤ R := by unfold L R;linarith
  have hsub : G ∩ V ⁻¹' Set.Ioc L R ⊆ X ⁻¹' Set.Ioo (1.01*t) (1.03*t) := by
    intro z hz
    have hu : U z < 0.004*ε := hz.1
    have hv : 1.015*t < V z ∧ V z ≤ 1.025*t := hz.2
    exact ⟨by linarith [h₁ z],by linarith [h₂ z (by linarith)]⟩
  have hprob := measureReal_mono (μ := μ) hsub
  unfold G at *
  rw [hi,hl _ _ hlr] at hprob
  apply le_trans _ hprob
  let w := exp (-2*1.03^2*t^2)
  have he : (0.01*ε)*w ≤ ∫ s in L..R, exp (-2*s^2) := by
    apply le_trans (b := ∫ _ in L..R, w)
    · rw [intervalIntegral.integral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by unfold L R;linarith) (exp_pos _).le
    refine intervalIntegral.integral_mono_on hlr intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) ..) ?_
    intro s h
    obtain ⟨hs,hR⟩ := h
    unfold L at hs
    unfold R at hR
    apply exp_le_exp.mpr
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ s) (by linarith : s ≤ 1.03*t) 2]
  exact le_trans (le_of_eq (by unfold w; ring)) (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ μ.real {z | U z < 0.004*ε} * sqrt (2/π)) |>.trans_eq (by ring))


/-- Squared normal derivative of the ground state on a half-side. -/
structure Weight (q : ℝ → ℝ) : Prop where
  cont : ContinuousOn q (Set.Icc 0 (1/2))
  pos : ∀ s : ℝ, 0 < s → s ≤ 1/2 → 0 < q s

def normFactor (q : ℝ → ℝ) (a : ℝ) := ∫ s in (0:ℝ)..a, (a-s)*q s

def normal (q : ℝ → ℝ) (J : ℝ → ℝ → ℝ) (a : ℝ) :=
  hingeIntegral (fun t s => q s * J t s) a (normFactor q a)

theorem Weight.restrict {q : ℝ → ℝ} (hq : Weight q) {a : ℝ} (ha' : a ≤ 1/2) :
    ContinuousOn (fun s => (a-s)*q s) (Set.Icc 0 a) :=
  (continuousOn_const.sub continuousOn_id).mul
    (hq.cont.mono (Set.Icc_subset_Icc le_rfl ha'))

theorem Weight.integrable {q : ℝ → ℝ} (hq : Weight q) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/2) :
    IntervalIntegrable (fun s => (a-s)*q s) volume 0 a :=
  ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le ha.le]; exact hq.restrict ha')

theorem Weight.bounds {q : ℝ → ℝ} (hq : Weight q) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/2) : 0 < normFactor q a ∧ normFactor q a ≤ normFactor q (1/2) := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  constructor
  · refine intervalIntegral.integral_pos ha (hq.restrict ha')
      (fun s hs => mul_nonneg (sub_nonneg.mpr hs.2) (hq.pos s hs.1 (hs.2.trans ha')).le) ?_
    exact ⟨a/2,⟨by linarith,by linarith⟩,
      mul_pos (by linarith) (hq.pos _ (by linarith) (by linarith))⟩
  · unfold normFactor
    apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl ha.le ha'
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        mul_nonneg (sub_nonneg.mpr hs.2) (hq.pos s hs.1 hs.2).le) (hq.integrable hp le_rfl))
    exact intervalIntegral.integral_mono_on_of_le_Ioo ha.le (hq.integrable ha ha')
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le ha.le]
        exact (hq.restrict (a := 1/2) le_rfl).mono (Set.Icc_subset_Icc le_rfl ha')))
      fun s hs => mul_le_mul_of_nonneg_right (by linarith) (hq.pos s hs.1 (hs.2.le.trans ha')).le

def Corner (J : ℝ → ℝ → ℝ) (b₀ b₁ ν η t : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ η*sqrt t → b₀*t^(1-ν) ≤ J t s ∧ J t s ≤ b₁*t^(1-ν)

theorem normal_small {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hq : Weight q)
    {b₀ b₁ ν η t a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hu : a ≤ η*sqrt t)
    (hj : Corner J b₀ b₁ ν η t) (hi : IntervalIntegrable (fun s => q s*J t s) volume 0 a) :
    b₀*t^(1-ν) ≤ normal q J a t ∧ normal q J a t ≤ b₁*t^(1-ν) := by
  have hn := (hq.bounds ha ha').1
  have h₁ := hq.integrable ha ha'
  have h₂ : IntervalIntegrable (fun s => (a-s)*(q s*J t s)) volume 0 a :=
    hi.continuousOn_mul (by fun_prop)
  have h₃ (s : ℝ) (hs : s ∈ Set.Ioo 0 a) : 0 ≤ (a-s)*q s :=
    mul_nonneg (sub_nonneg.mpr hs.2.le) (hq.pos _ hs.1 (hs.2.le.trans ha')).le
  unfold normal hingeIntegral
  rw [le_div_iff₀ hn,div_le_iff₀ hn]
  unfold normFactor
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  constructor
  · refine intervalIntegral.integral_mono_on_of_le_Ioo ha.le (h₁.const_mul _) h₂ ?_
    intro s hs
    rw [← mul_assoc (a-s) (q s),mul_comm (b₀*_)]
    exact mul_le_mul_of_nonneg_left (hj s hs.1.le (hs.2.le.trans hu)).1 (h₃ s hs)
  · refine intervalIntegral.integral_mono_on_of_le_Ioo ha.le h₂ (h₁.const_mul _) ?_
    intro s hs
    rw [← mul_assoc (a-s) (q s),mul_comm (b₁*_)]
    exact mul_le_mul_of_nonneg_left (hj s hs.1.le (hs.2.le.trans hu)).2 (h₃ s hs)

/-- Bridge data at one side. Corner, tail and two-defect comparisons
are the analytical inputs, independent of cut profiles and scale nodes. -/
def Bridge (μ : Measure Ω) (X : Ω → ℝ) (q : ℝ → ℝ) (J : ℝ → ℝ → ℝ) : Prop :=
  Weight q ∧ Measurable X ∧ (∀ z, 0 ≤ X z) ∧ PeakData μ X ∧
  ∃ b₀ b₁ ν η C E : ℝ, 0 < b₀ ∧ 0 < b₁ ∧ 1 < ν ∧ 0 < η ∧ 0 ≤ C ∧ 0 ≤ E ∧
    TailUpper μ X C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      Corner J b₀ b₁ ν η t ∧ TwoDefects (tail μ X) (fun s => q s * J t s) E t

/-- After reflection of the right half-side, the two types of extreme
profiles are the vertex profile and a normalized left hinge. -/
def Extreme (q : ℝ → ℝ) (J : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  f = (fun t => J t 0) ∨ ∃ a, 0 < a ∧ a ≤ 1/2 ∧ f = normal q J a

theorem extremes {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hb : Bridge μ X q J) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1/2 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ),
      ∀ f : ℝ → ℝ, Extreme q J f →
        bracket e (fun x => f (x^2*T)) ≤ -exp (-0.28/T) := by
  obtain ⟨hq,hX,h₀,hp,b₀,b₁,ν,η,C,E,hb₀,hb₁,hν,hη,hC,hE,hD,hboth⟩ := hb
  filter_upwards [vertex_node hb₀ hb₁ hν] with e hv'
  obtain ⟨he₀,he,hv⟩ := hv'
  let ε := η*e/sqrt 2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨c,hc,hl⟩ := band_of_peak hp hε
  have hlarge := large_hinges (M := normFactor q (1/2))
    hX h₀ he₀ he hε hc hl (add_nonneg hC hE)
  refine ⟨he₀,he,?_⟩
  filter_upwards [hlarge,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 0.09)),(scaled_time he₀).eventually hboth,
      (scaled_time (by norm_num : (0:ℝ) < 1/2)).eventually hboth,
      (scaled_time (by norm_num : (0:ℝ) < 3/4)).eventually hboth,
      (scaled_time zero_lt_one).eventually hboth]
    with T hL (hT : 0 < T) (hT' : T < 0.09) h₁ h₂ h₃ h₄
  have hh : ∀ x : ℝ, e ≤ x → ε*sqrt (2*T) ≤ η*sqrt (x^2*T) := by
    intro x hx
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_mul (sq_nonneg _), sqrt_sq (he₀.le.trans hx)]
    unfold ε
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (sqrt_nonneg _)) hη.le
  have hsmall (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) (hae : a ≤ ε*sqrt (2*T)) (x : ℝ)
      (hx : e ≤ x) (hj : Corner J b₀ b₁ ν η (x^2*T) ∧
        TwoDefects (tail μ X) (fun s => q s * J (x^2*T) s) E (x^2*T)) :=
    normal_small hq ha ha' (hae.trans (hh x hx)) hj.1 (hj.2.1 _ ha.le ha')
  intro f hf
  rcases hf with rfl|⟨a,ha,ha',rfl⟩
  · exact hv T hT (by linarith) _ ⟨h₁.1 0 le_rfl (by positivity),
      h₂.1 0 le_rfl (by positivity),h₃.1 0 le_rfl (by positivity),h₄.1 0 le_rfl (by positivity)⟩
  · rcases le_total a (ε*sqrt (2*T)) with h|h
    · have hs := hsmall a ha ha' h
      exact hv T hT (by linarith) _ ⟨hs _ le_rfl h₁,hs _ he.le h₂,
        hs _ (by linarith) h₃,hs _ (by linarith) h₄⟩
    · have hn := hq.bounds ha ha'
      exact hL a _ h ha' (largeJet_of_defects hX h₀ he₀ he hC hE hD ha.le ha' hT hT'.le
        (fun t s => q s * J t s) ⟨h₁.2,h₂.2,h₃.2,h₄.2⟩ hn.1 hn.2)

/-- Four-time cut detection, uniformly over all probability mixtures
of the normalized extreme profiles. -/
theorem four_time {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hb : Bridge μ X q J)
    {Θ : Type*} [MeasurableSpace Θ] :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1/2 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ),
      ∀ (ν : Measure Θ) [IsProbabilityMeasure ν] (F : Θ → ℝ → ℝ),
      (∀ᵐ z ∂ν, Extreme q J (F z)) →
      (∀ t : ℝ, 0 < t → Integrable (fun z => F z t) ν) →
      bracket e (fun x => ∫ z, F z (x^2*T) ∂ν) ≤ -exp (-0.28/T) := by
  filter_upwards [extremes hb] with e h'
  obtain ⟨h₀,he,h⟩ := h'
  refine ⟨h₀,he,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with T hT (ht : 0 < T)
  intro ν _ F hF hi
  exact mixture (fun z x => F z (x^2*T))
    ⟨hi _ (by positivity), hi _ (by positivity), hi _ (by positivity), hi _ (by positivity)⟩
    (hF.mono fun z hz => hT _ hz)

/-- Interface to the heat-jet contradiction of Section 9. -/
theorem detection {q g : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hb : Bridge μ X q J)
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    (F : Θ → ℝ → ℝ) (hF : ∀ᵐ z ∂ν, Extreme q J (F z))
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun z => F z t) ν)
    (hg : ∀ t : ℝ, 0 < t → g t = ∫ z, F z t ∂ν) : Detection g := by
  obtain ⟨e,h₀,he,h⟩ := (four_time (Θ := Θ) hb).exists
  refine ⟨e,h₀,he,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with T hT (ht : 0 < T)
  simp only [bracket]
  rw [hg _ (by positivity),hg _ (by positivity),hg _ (by positivity),hg _ (by positivity)]
  exact hT ν F hF hi


/-- Separation with uniform thresholds under the normalization
β + ‖v‖ = 1 and projection estimate ‖v‖ ≤ A β. The amplitudes, the
jet and the mixture may all change with the observation scale. -/
theorem uniform_separation {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hb : Bridge μ X q J)
    {Θ : Type*} [MeasurableSpace Θ] {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ),
      ∀ (ν : Measure Θ) [IsProbabilityMeasure ν] (F : Θ → ℝ → ℝ),
      (∀ᵐ z ∂ν, Extreme q J (F z)) →
      (∀ t : ℝ, 0 < t → Integrable (fun z => F z t) ν) →
      ∀ (β r a b c : ℝ) (v : ℝ → ℝ), β+r = 1 → r ≤ A*β →
      AtNodes e (fun x => |v x - (a+b*sqrt (x^2*T)+c*(x^2*T))| ≤
        (B*r)*exp (-0.30/(x^2*T))) →
      ¬Contact e β v (fun x => ∫ z, F z (x^2*T) ∂ν) := by
  obtain ⟨e,h₀,he,h⟩ := (four_time (Θ := Θ) hb).exists
  refine ⟨e,h₀,he,?_⟩
  filter_upwards [h,Four.uniform h₀ he (mul_nonneg hB hA)] with T hT hu
  intro ν _ F hF hi β r a b c v hs hr hv
  have hp : 0 < β := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hA hn]
  have hle : B*r ≤ B*A*β := by rw [mul_assoc]; gcongr
  refine hu β a b c v _ hp ?_ (hT ν F hF hi)
  exact ⟨hv.1.trans (by gcongr),hv.2.1.trans (by gcongr),
    hv.2.2.1.trans (by gcongr),hv.2.2.2.trans (by gcongr)⟩

/-- Energy cost of the two neighboring exits, for r the horizontal
range, d the vertical maximum, and a the negative part of cot δ. -/
theorem adjacent_action {r d a : ℝ} (ha : a^2 ≤ 1/3) (h : 1 ≤ r+2*a*d) :
    3/7 ≤ r^2+d^2 := by
  nlinarith only [sq_nonneg (2*a*r-d),pow_le_pow_left₀ zero_le_one h 2,
    mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg r) (sq_nonneg d))]

open scoped RealInnerProductSpace

/-- Compactness of the unit sphere turns one-dimensional bridge
maximum estimates into the tail needed for the reflected hinge.
Here v is the bridge vector at a maximizing time for X. -/
theorem upper_of_projections {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (v : Ω → V) (hx : ∀ z, X z ^ 2 ≤ (4/3) * ‖v z‖^2)
    (hdir : ∀ u : V, ‖u‖ = 1 → ∀ s : ℝ, 0 < s →
      μ.real {z | s ≤ ⟪u,v z⟫} ≤ exp (-2*s^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ TailUpper μ X C := by
  obtain ⟨S,hS,hfin,hnet⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_sphere (0:V) 1).totallyBounded (1/10) (by norm_num)
  refine ⟨hfin.toFinset.card,by positivity,?_⟩
  intro s hs
  let U := fun u : V => {z : Ω | 3/4*s ≤ ⟪u,v z⟫}
  have h : {z | s ≤ X z} ⊆ ⋃ u ∈ hfin.toFinset, U u := by
    intro z hz
    have hsq := (pow_le_pow_left₀ hs.le (show s ≤ X z from hz) 2).trans (hx z)
    have hv : 0 < ‖v z‖ := by
      nlinarith [sq_pos_of_pos hs, norm_nonneg (v z)]
    let w := ‖v z‖⁻¹ • v z
    have hw : w ∈ Metric.sphere (0:V) 1 := by
      rw [Metric.mem_sphere,dist_zero_right]
      unfold w
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv.ne']
    obtain ⟨u,hu,hd⟩ := Set.mem_iUnion₂.mp (hnet hw)
    refine Set.mem_iUnion₂.mpr ⟨u,hfin.mem_toFinset.mpr hu,?_⟩
    change 3/4*s ≤ ⟪u,v z⟫
    rw [Metric.mem_ball,dist_eq_norm] at hd
    have hle := (le_abs_self ⟪w-u,v z⟫).trans
      (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (w-u) (v z))
    rw [inner_sub_left,show ⟪w,v z⟫ = ‖v z‖ by
      unfold w
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp] at hle
    have hsmall : 3/4*s ≤ 9/10*‖v z‖ := by
      nlinarith [sq_pos_of_pos hs]
    linarith [mul_le_mul_of_nonneg_right hd.le hv.le]
  apply le_trans ((measureReal_mono (μ := μ) h (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _))
  calc
    _ ≤ ∑ _u ∈ hfin.toFinset, exp (-s^2) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu' := hS (hfin.mem_toFinset.mp hu)
      rw [Metric.mem_sphere,dist_zero_right] at hu'
      exact (hdir u hu' _ (by positivity : 0 < 3/4*s)).trans (exp_le_exp.mpr (by nlinarith))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- A fixed-width midpoint interval gives the lower logarithmic rate
without losing the constant 2 in the exponent. -/
theorem tail_lower (hp : PeakData μ X) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → c * exp (-2*(s+2)^2) ≤ tail μ X s := by
  obtain ⟨U,V,h₁,_,hs,hl,hi⟩ := hp
  have hg := hs 1 zero_lt_one
  have hπ := Real.pi_pos
  refine ⟨μ.real {z | U z < 1} * sqrt (2/π),by positivity,?_⟩
  intro s h
  have hsub : {z | U z < 1} ∩ V ⁻¹' Set.Ioc (s+1) (s+2) ⊆ {z | s ≤ X z} := by
    intro z hz
    have hu : U z < 1 := hz.1
    have hv : s+1 < V z := hz.2.1
    exact show s ≤ X z by linarith [h₁ z]
  have hprob := measureReal_mono (μ := μ) hsub
  rw [hi,hl _ _ (by linarith),← mul_assoc] at hprob
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hprob
  apply le_trans (b := ∫ _ in (s+1)..(s+2), exp (-2*(s+2)^2))
  · rw [intervalIntegral.integral_const,smul_eq_mul,show s+2-(s+1) = 1 by ring,one_mul]
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) ..) ?_
  intro t ht
  apply exp_le_exp.mpr
  nlinarith [pow_le_pow_left₀ (by linarith [ht.1] : 0 ≤ t) ht.2 2]

theorem log_tail (hp : PeakData μ X) :
    (∀ s : ℝ, 0 < s → 0 < tail μ X s) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s in atTop, -2-ε ≤ log (tail μ X s)/s^2 := by
  obtain ⟨c,hc,h⟩ := tail_lower hp
  refine ⟨fun s hs => lt_of_lt_of_le (by positivity) (h s hs),?_⟩
  intro ε hε
  have hlim : Tendsto (fun s : ℝ => -2-8/s+(log c-8)/s^2) atTop (𝓝 (-2)) := by
    simpa using ((tendsto_const_nhds (x := (-2:ℝ))).sub
      ((tendsto_id (α := ℝ) (x := atTop)).const_div_atTop 8)).add
      ((tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ) ≠ 0)).const_div_atTop (log c-8))
  filter_upwards [hlim.eventually (lt_mem_nhds (show -2-ε < -2 by linarith)),
      eventually_gt_atTop (0:ℝ)] with s hs hs'
  refine le_trans (le_of_lt hs) ?_
  change -2-8/s+(log c-8)/s^2 ≤ _
  have hl := log_le_log (by positivity) (h s hs')
  rw [log_mul hc.ne' (exp_pos _).ne',log_exp] at hl
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by field_simp; ring)) hl

/-- Inclusion–exclusion at a fixed positive starting height.
The overlap and a remote exit enter with opposite signs. -/
theorem exit_error {G L R N : Set Ω} {b : ℝ} (hg : MeasurableSet G)
    (hr : MeasurableSet R) (h₁ : L ∪ R ⊆ Gᶜ) (h₂ : Gᶜ ⊆ L ∪ R ∪ N)
    (hi : μ.real (L ∩ R) ≤ b) (hn : μ.real N ≤ b) :
    |μ.real G - (1 - μ.real L - μ.real R)| ≤ b := by
  have h := measureReal_mono (μ := μ) h₁
  have h' := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
  rw [measureReal_compl hg,probReal_univ] at h h'
  exact abs_le.mpr ⟨by linarith [measureReal_union_le (μ := μ) L R],
    by linarith [measureReal_union_add_inter (s := L) (μ := μ) hr]⟩

/-- Input from the heat-kernel ratio at positive starting height,
the marginal neighboring exits and the two large-deviation bounds.
No convergence of the joint exit probability is needed. -/
def ExitData (Θ : Type*) [MeasurableSpace Θ] (D H : ℝ → ℝ) (C t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 →
    ∃ (ν : ℝ → Measure Θ) (G L R N : ℝ → Set Θ),
    Tendsto (fun δ => (ν δ).real (G δ)) (𝓝[>] (0:ℝ)) (𝓝 (H s)) ∧
    Tendsto (fun δ => (ν δ).real (L δ)) (𝓝[>] (0:ℝ)) (𝓝 (D (s/sqrt (2*t)))) ∧
    Tendsto (fun δ => (ν δ).real (R δ)) (𝓝[>] (0:ℝ)) (𝓝 (D ((1-s)/sqrt (2*t)))) ∧
    ∀ᶠ δ in 𝓝[>] (0:ℝ), IsProbabilityMeasure (ν δ) ∧
      MeasurableSet (G δ) ∧ MeasurableSet (R δ) ∧ L δ ∪ R δ ⊆ (G δ)ᶜ ∧
      (G δ)ᶜ ⊆ L δ ∪ R δ ∪ N δ ∧
      (ν δ).real (L δ ∩ R δ) ≤ C * exp (-0.35/t) ∧ (ν δ).real (N δ) ≤ C * exp (-0.35/t)

theorem two_defects_of_exits {Θ : Type*} [MeasurableSpace Θ]
    {D H : ℝ → ℝ} {C t : ℝ} (hex : ExitData Θ D H C t)
    (hi : ∀ a, 0 ≤ a → a ≤ 1/2 → IntervalIntegrable H volume 0 a) :
    TwoDefects D H C t := by
  refine ⟨hi,?_⟩
  intro s hs hs'
  obtain ⟨ν,G,L,R,N,hg,hl,hr,h⟩ := hex s hs hs'
  refine le_of_tendsto (hg.sub (((tendsto_const_nhds (x := (1:ℝ))).sub hl).sub hr)).abs ?_
  filter_upwards [h] with δ hδ
  obtain ⟨hm,hG,hR,h₁,h₂,hI,hN⟩ := hδ
  exact exit_error hG hR h₁ h₂ hI hN

/-- Radius bound at a point attaining the maximum. The coefficient a
is the negative part of cot δ, so X ≤ -b + a |Z|. -/
theorem projection_radius {a b y x : ℝ} (ha : a^2 ≤ 1/3) (hx : 0 ≤ x)
    (hy : x ≤ -b+a*y) : x^2 ≤ (4/3)*(b^2+y^2) := by
  nlinarith only [sq_nonneg (a*b+y),pow_le_pow_left₀ hx hy 2,
    mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg b) (sq_nonneg y))]

/-- The retained bridge inputs suffice for the four-time theorem. In
particular, the projected maximum laws can be imposed on any space
containing the bridge, and the exit probabilities can use separate
conditional laws for each starting height. -/
theorem bridge_of_exits {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hq : Weight q) (hX : Measurable X)
    (h₀ : ∀ z, 0 ≤ X z) (hp : PeakData μ X)
    (v : Ω → V) (b y : Ω → ℝ) {a : ℝ} (ha : a^2 ≤ 1/3)
    (hy : ∀ z, X z ≤ -b z+a*y z) (hv : ∀ z, ‖v z‖^2 = (b z)^2+(y z)^2)
    (M : V → Ω → ℝ) (hmax : ∀ u z, ⟪u,v z⟫ ≤ M u z)
    (hm : ∀ u : V, ‖u‖ = 1 → ∀ s : ℝ, 0 < s →
      μ.real {z | s ≤ M u z} = exp (-2*s^2))
    {b₀ b₁ ν η E : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hν : 1 < ν) (hη : 0 < η)
    (hE : 0 ≤ E) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Corner J b₀ b₁ ν η t ∧
      ContinuousOn (fun s => q s * J t s) (Set.Icc 0 (1/2)) ∧
      ExitData Θ (tail μ X) (fun s => q s * J t s) E t) :
    Bridge μ X q J := by
  have hx (z : Ω) : X z ^ 2 ≤ (4/3) * ‖v z‖^2 := by
    rw [hv]
    exact projection_radius ha (h₀ z) (hy z)
  have hdir (u : V) (hu : ‖u‖ = 1) (s : ℝ) (hs : 0 < s) :
      μ.real {z | s ≤ ⟪u,v z⟫} ≤ exp (-2*s^2) := by
    rw [← hm u hu s hs]
    exact measureReal_mono (μ := μ) (fun z hz => le_trans hz (hmax u z))
  obtain ⟨C,hC,hd⟩ := upper_of_projections v hx hdir
  refine ⟨hq,hX,h₀,hp,b₀,b₁,ν,η,C,E,hb₀,hb₁,hν,hη,hC,hE,hd,?_⟩
  filter_upwards [h] with t ht
  refine ⟨ht.1,two_defects_of_exits ht.2.2 ?_⟩
  intro r hr hr'
  exact ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hr]
    exact ht.2.1.mono (Set.Icc_subset_Icc le_rfl hr'))


/-- Pointwise limits of finite convex combinations suffice as well.
This version does not require a measurable choice of hinge parameters. -/
theorem four_time_hull {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hb : Bridge μ X q J) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1/2 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ),
      ∀ f ∈ closure (convexHull ℝ {f | Extreme q J f}),
        bracket e (fun x => f (x^2*T)) ≤ -exp (-0.28/T) := by
  filter_upwards [extremes hb] with e h
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2] with T hT
  let W := fun f : ℝ → ℝ => bracket e (fun x => f (x^2*T))
  let B := -exp (-0.28/T)
  let S := {f | W f ≤ B}
  have hclosed : IsClosed S :=
    isClosed_le (by unfold W bracket; fun_prop) continuous_const
  have hc : Convex ℝ S := by
    intro f hf g hg a b ha hb' hab
    change W (a • f + b • g) ≤ B
    rw [show W (a • f + b • g) = a * W f + b * W g by
      unfold W bracket
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring]
    exact (add_le_add (mul_le_mul_of_nonneg_left (show W f ≤ B from hf) ha)
      (mul_le_mul_of_nonneg_left (show W g ≤ B from hg) hb')).trans_eq
      (by rw [← add_mul,hab,one_mul])
  exact fun _ hf => closure_minimal (convexHull_min (fun f hf' => hT f hf') hc)
    hclosed hf

theorem detection_hull {q g : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hb : Bridge μ X q J)
    (hg : g ∈ closure (convexHull ℝ {f | Extreme q J f})) : Detection g := by
  obtain ⟨e,h₀,he,h⟩ := (four_time_hull hb).exists
  exact ⟨e,h₀,he,h.mono fun _ hT => hT g hg⟩

end Hinge
end Polygon
