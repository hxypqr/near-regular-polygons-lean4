import Polygon.BridgePeak

/-! Action lower bounds for a scalar bridge coordinate and a transverse
bridge. The two endpoint conditions give two complementary arcs between
any two times. -/
noncomputable section
namespace Polygon.Hinge.Tent
open Filter Topology MeasureTheory Set Metric Real intervalIntegral

def start : Time := ⟨0,by simp⟩
def finish : Time := ⟨1,by simp⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℝ → E}

def length (v : ℝ → E) (t : ℝ) := ∫ x in (0:ℝ)..t, ‖v x‖
def action (v : ℝ → E) := (∫ x in (0:ℝ)..1, ‖v x‖^2) / 4

structure Lift (f : C(Time,E)) (v : ℝ → E) : Prop where
  velocity : IntervalIntegrable v volume 0 1
  energy : IntervalIntegrable (fun x => ‖v x‖^2) volume 0 1
  integral : ∀ t, f t = ∫ x in (0:ℝ)..t.val, v x
  closed : f finish = 0

omit [NormedSpace ℝ E] in
private lemma sub_int (hv : IntervalIntegrable v volume 0 1)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable v volume s t := by
  apply hv.mono_set
  rw [uIcc_of_le zero_le_one]
  intro x hx
  exact ⟨(le_inf hs.1 ht.1).trans hx.1,hx.2.trans (sup_le hs.2 ht.2)⟩

private lemma chord_le (hv : IntervalIntegrable v volume 0 1)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    dist (∫ x in (0:ℝ)..t, v x) (∫ x in (0:ℝ)..s, v x) ≤ length v t - length v s := by
  have hi := sub_int hv (s:=0) (by simp) hs
  have hj := sub_int hv hs ht
  unfold length
  rw [dist_eq_norm,← integral_add_adjacent_intervals hi hj,
    ← integral_add_adjacent_intervals hi.norm hj.norm,add_sub_cancel_left,add_sub_cancel_left]
  exact norm_integral_le_integral_norm hst

namespace Lift
variable {f : C(Time,E)} (h : Lift f v)
include h

theorem at_start : f start = 0 := by rw [h.integral]; simp [start]

theorem ordered (s t : Time) (hst : s ≤ t) :
    dist (f t) (f s) ≤ length v 1 / 2 := by
  have hd (i j : Time) (hij : i ≤ j) : dist (f j) (f i) ≤ length v j - length v i := by
    rw [h.integral,h.integral]
    exact chord_le h.velocity i.property j.property hij
  have h₀ := hd start s s.property.1
  have h₁ := hd t finish t.property.2
  rw [h.at_start,dist_zero_right, show length v start = 0 by simp [length,start]] at h₀
  rw [h.closed,dist_zero_left] at h₁
  change ‖f t‖ ≤ length v 1 - length v t at h₁
  have h₂ : dist (f t) (f s) ≤ ‖f t‖ + ‖f s‖ := by
    rw [dist_eq_norm]; exact norm_sub_le _ _
  linarith only [h₀,h₁,h₂,hd s t hst]

theorem chord (s t : Time) : dist (f t) (f s)^2 ≤ action v := by
  have hle : dist (f t) (f s) ≤ length v 1 / 2 := by
    rcases le_total s t with hst|hst
    · exact h.ordered s t hst
    · rw [dist_comm]; exact h.ordered t s hst
  let a := dist (f t) (f s)
  have hc : IntervalIntegrable (fun _ : ℝ => 4*a^2) volume 0 1 := intervalIntegrable_const
  have hi : (∫ x in (0:ℝ)..1, (4*a)*‖v x‖) ≤
      ∫ x in (0:ℝ)..1, ‖v x‖^2 + 4*a^2 := by
    apply integral_mono_on zero_le_one (h.velocity.norm.const_mul _) (h.energy.add hc)
    intro x _
    linarith only [sq_nonneg (‖v x‖ - 2*a)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h.energy hc,
    intervalIntegral.integral_const,sub_zero,one_smul] at hi
  have h₁ : 2*a ≤ length v 1 := by unfold a; linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*a from mul_nonneg (by norm_num) dist_nonneg)
  unfold length at h₂
  change a^2 ≤ action v
  unfold action
  linarith only [hi,h₂]

end Lift
def spread (b : Curve) := peak b + peak (-b)

lemma spread_ge (b : Curve) (s t : Time) : b t - b s ≤ spread b := by
  have h₁ := (attained b).2 (mem_range_self t)
  have h₂ : -(b s) ≤ peak (-b) := (attained (-b)).2 (mem_range_self s)
  unfold spread
  linarith

lemma spread_nonneg (b : Curve) : 0 ≤ spread b := by
  simpa only [sub_self] using spread_ge b start start

theorem spread_action {b : Curve} {u : ℝ → ℝ} (h : Lift b u) :
    (spread b)^2 ≤ action u := by
  obtain ⟨t,ht⟩ := (attained b).1
  obtain ⟨s,hs⟩ := (attained (-b)).1
  have he : -(b s) = peak (-b) := hs
  have h₁ := h.chord s t
  rw [Real.dist_eq,sq_abs,ht,sub_eq_add_neg,he] at h₁
  exact h₁

theorem radius_action {f : C(Time,E)} (h : Lift f v) : ‖f‖^2 ≤ action v := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn ⟨start,mem_univ _⟩
    (f.continuous.norm.continuousOn (s := univ))
  have h₁ : ‖f‖ ≤ ‖f t‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    fun s => ht (mem_univ s)
  have h₂ := h.chord start t
  rw [h.at_start,dist_zero_right] at h₂
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂

def Large (E : Type) [NormedAddCommGroup E] : Set (Curve × C(Time,E)) :=
  {p | 0.36 ≤ (spread p.1)^2 + ‖p.2‖^2}

omit [NormedSpace ℝ E] in
lemma large_closed : IsClosed (Large E) := by
  unfold Large spread
  apply isClosed_le continuous_const
  exact (((continuous_peak.comp continuous_fst).add
    (continuous_peak.comp continuous_fst.neg)).pow 2).add (continuous_snd.norm.pow 2)

lemma double_hit {r d a : ℝ} (ha : a^2 ≤ 1/3) (h : 0.95 ≤ r+2*a*d) :
    0.36 ≤ r^2+d^2 := by
  have h' := adjacent_action (r := 20*r/19) (d := 20*d/19) ha (by linarith)
  linarith

/-- Closed-set upper estimate for the joint pinned bridge in physical
units. The rate here uses one quarter of the integrated squared speed. -/
def ClosedUpper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : Ω → Curve) (Z : Ω → C(Time,E)) : Prop :=
  ∀ F : Set (Curve × C(Time,E)), IsClosed F → ∀ c d : ℝ, 0 < c → c < d →
    (∀ p ∈ F, ∀ (u : ℝ → ℝ) (v : ℝ → E), Lift p.1 u → Lift p.2 v →
      d ≤ action u + action v) →
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      μ.real {ω | (√(2*t) • b ω,√(2*t) • Z ω) ∈ F} ≤ exp (-c/t)

theorem rare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b : Ω → Curve} {Z : Ω → C(Time,E)} (h : ClosedUpper μ b Z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      μ.real {ω | (√(2*t) • b ω,√(2*t) • Z ω) ∈ Large E} ≤ exp (-0.35/t) := by
  apply h (Large E) large_closed 0.35 0.36 (by norm_num) (by norm_num)
  exact fun _ hp _ _ hu hv => le_trans hp (add_le_add (spread_action hu) (radius_action hv))

end Polygon.Hinge.Tent
