import Mathlib

/-! Integration of a continuous field through a shrinking strip in a
side chart. The identity includes columns of zero height. -/
noncomputable section
namespace Polygon.Capacity.Side
open Filter Set MeasureTheory
open scoped Topology

def average (G : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in (0:ℝ)..1, G x (f x * t)

def stripEnergy (G : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in a..b, ∫ y in (0:ℝ)..f x, G x y

variable {G : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}

lemma strip_eq (G : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (E a b : ℝ) :
    stripEnergy G f a b / E = ∫ x in a..b, average G f x * (f x / E) := by
  rw [stripEnergy,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  have he := intervalIntegral.smul_integral_comp_mul_left (G x) (a := 0) (b := 1) (f x)
  rw [mul_zero,mul_one,smul_eq_mul] at he
  dsimp only
  rw [← he,mul_comm (f x),average,mul_div_assoc]

lemma average_cont (hG : Continuous (Function.uncurry G)) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (average G f) (Icc a b) := by
  rw [continuousOn_iff_continuous_restrict] at hf ⊢
  let g := fun x : Icc a b => fun t : ℝ => G x (f x * t)
  have hc : Continuous (Function.uncurry g) :=
    hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((hf.comp continuous_fst).mul continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

lemma average_error (hG : Continuous (Function.uncurry G)) {x c ε : ℝ}
    (h : ∀ y ∈ Icc (0:ℝ) (f x), |c - G x y| ≤ ε) (hx : 0 ≤ f x) :
    |c - average G f x| ≤ ε := by
  have hi : IntervalIntegrable (fun t => G x (f x * t)) volume 0 1 :=
    (hG.comp (continuous_const.prodMk (continuous_const.mul continuous_id))).intervalIntegrable _ _
  calc
    _ = |∫ t in (0:ℝ)..1, c - G x (f x * t)| := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
        sub_zero,one_smul,average]
    _ ≤ ∫ t in (0:ℝ)..1, |c - G x (f x * t)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0:ℝ)..1, ε :=
      intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const.sub hi).abs
        intervalIntegrable_const (fun t ht => h _ ⟨mul_nonneg hx ht.1,
          mul_le_of_le_one_right hx ht.2⟩)
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,one_smul]

/-- The field G is a local coordinate extension of the squared gradient,
including the arclength Jacobian. Only the part near y = 0 is used. -/
structure Field (G : ℕ → ℝ → ℝ → ℝ) (q : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ∀ᶠ i in atTop, Continuous (Function.uncurry (G i))
  base : TendstoUniformlyOn (fun i x => G i x 0) q atTop (Icc a b)
  vertical : ∀ ε > (0:ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ x ∈ Icc a b,
    ∀ y ∈ Icc (0:ℝ) δ, |G i x y - G i x 0| < ε

theorem Field.limit {G : ℕ → ℝ → ℝ → ℝ} {q : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (H : Field G q a b) (hn : ∀ᶠ i in atTop, ∀ x ∈ Icc a b, 0 ≤ f i x)
    (hf : TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b)) :
    TendstoUniformlyOn (fun i => average (G i) (f i)) q atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,hv⟩ := H.vertical _ he
  filter_upwards [H.cont,hn,hv,Metric.tendstoUniformlyOn_iff.mp H.base _ he,
    Metric.tendstoUniformlyOn_iff.mp hf _ hδ] with i hi hn' hv' hb hf'
  intro x hx
  have h₁ := hf' x hx
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (hn' x hx)] at h₁
  have h₂ := hb x hx
  rw [Real.dist_eq] at h₂
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (average_error (f := f i) (c := q x) (ε := ε/2) hi ?_ (hn' x hx))
    (half_lt_self hε)
  intro y hy
  have h₃ := hv' x hx y ⟨hy.1,hy.2.trans h₁.le⟩
  rw [abs_lt] at h₂ h₃
  rw [abs_le]
  constructor <;> linarith

end Polygon.Capacity.Side
