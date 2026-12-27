import Polygon.BridgePower

/-! Corner bounds from the time-one ground state and a one-wall law. -/
noncomputable section
namespace Polygon.SideKernel
open Set Real Chord Contact Tangential Filter Topology Hinge Hinge.Tent MeasureTheory Clusters
variable {n : ℕ} [NeZero n] {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Body}
    {D : Excursion μ (Chord.slope n) E} {P : Joint D V} {g : ℕ → Boundary R → ℝ}
    {f : Boundary R → ℝ} {F : Folding R g f} {q : ℝ → ℝ}


def seed (R : Body) := 4*π*exp (-eigen R 0)

lemma seed_pos (R : Body) : 0 < seed R := by unfold seed; positivity

lemma first_term (F : Folding R g f) (hg : Growth (eigen R) g)
    (h₀ : ∀ x, g 0 x = 1) (s : ℝ) : seed R ≤ F.profile 1 s := by
  obtain ⟨u,hs,hu⟩ := hg.dominator (eigen_nonneg R) one_pos (heat_summable R (half_pos one_pos))
  have ht := Summable.of_norm_bounded hs (fun j => hu j (F.γ s))
  have he := ht.le_tsum 0 (fun _ _ => by unfold boundaryTerm; positivity)
  simpa [seed,boundaryTerm,h₀,Folding.profile,boundaryProfile] using he

/-- A two-sided power estimate for the squared ground-state normal derivative.
Only a one-sided small-level estimate is needed for the excursion law. -/
def Density (q : ℝ → ℝ) (A B ν η : ℝ) :=
  ∀ x : ℝ, 0 < x → x ≤ η → A*x^(2*(ν-1)) ≤ q x ∧ q x ≤ B*x^(2*(ν-1))

def Small (D : Excursion μ (Chord.slope n) E) (C ν η : ℝ) :=
  ∀ x : ℝ, 0 < x → x ≤ η →
    1 - tail μ D.X (x/√2) ≤ C*x^(2*(ν-1))

lemma bounds_scaled {c A B C u v w J r p : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hr : 0 < r) (hp : 0 < p)
    (hl : A*r ≤ u) (hu : u ≤ B*r) (hv : A*(r*p) ≤ v)
    (hw : c ≤ w) (h : v*w ≤ u*J) (h' : u*J ≤ C*(r*p)) :
    A*c/B*p ≤ J ∧ J ≤ C/A*p := by
  have hx : 0 < u := (mul_pos hA hr).trans_le hl
  constructor
  · apply le_of_mul_le_mul_left _ hx
    refine le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
    have hv' : 0 ≤ v := (show 0 ≤ A*(r*p) by positivity).trans hv
    refine le_trans ?_ ((mul_le_mul hv hw hc.le hv').trans h)
    field_simp
    exact le_rfl
  · apply le_of_mul_le_mul_left _ hx
    refine h'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity)))
    field_simp
    exact le_rfl

theorem Values.corner (data : Values P F q) (hn : 3 ≤ n) (hR : Regular n R)
    (hg : Growth (eigen R) g) (hc : ∀ j, Continuous (g j))
    (h₀ : ∀ x, g 0 x = 1) {A B C ν η : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hC : 0 < C) (he : 0 < η) (he' : η ≤ 1/2)
    (hq : Density q A B ν η) (hp : Small D C ν η) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1) : Corner F.profile (A*seed R/B) (C/A) ν η t := by
  have bound (s : ℝ) (hs : 0 < s) (hs' : s ≤ η*√t) :
      F.profile t s ∈ Icc (A*seed R/B*t^(1-ν)) (C/A*t^(1-ν)) := by
    have hst : s/√t ≤ η := (div_le_iff₀ (sqrt_pos.mpr ht)).mpr hs'
    have h1 : s < √t := hs'.trans_lt (mul_lt_of_lt_one_left (sqrt_pos.mpr ht) (by linarith))
    have h2 := h1.trans_le (sqrt_le_one.mpr ht')
    have h3 : s ≤ η := hs'.trans (mul_le_of_le_one_right he.le (sqrt_le_one.mpr ht'))
    have hw := (hq _ (by positivity) hst).1
    have hl := hp _ (by positivity) hst
    rw [power_rescale hs ht] at hw
    rw [power_rescale hs ht, div_div, mul_comm (√t), ← sqrt_mul (by positivity)] at hl
    exact bounds_scaled (seed_pos _) hA hB hC (by positivity) (by positivity)
      (hq s hs h3).1 (hq s hs h3).2 hw (first_term F hg h₀ _)
      (data.scale_bound hn ht ht' hs h1) ((data.one_wall hn hR ht hs h2).trans hl)
  intro s hs hs'
  rcases hs.eq_or_lt with rfl | hs
  · have hf := ((F.side hg hc).2 t ht).1.continuousWithinAt
      (show (0:ℝ) ∈ Icc 0 (1/2) by constructor <;> norm_num)
    have ht₀ : Tendsto (F.profile t) (𝓝[>] 0) (𝓝 (F.profile t 0)) :=
      hf.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))
    apply isClosed_Icc.mem_of_tendsto ht₀
    filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT (by positivity : 0 < η*√t)] with u hu hu'
    exact bound u hu hu'.2
  exact bound s hs hs'

end Polygon.SideKernel
