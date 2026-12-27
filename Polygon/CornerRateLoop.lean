import Polygon.Basic

/-! The action threshold for loops escaping every disk of prescribed
diameter. Split a loop at half its arclength and take the midpoint
of the chord between the resulting two endpoints. -/

noncomputable section
namespace Polygon.CornerRate
open MeasureTheory Set Filter Topology Real Metric intervalIntegral

abbrev BridgePath := C(Icc (0:ℝ) 1, Plane)

def Fail (a : ℝ) : Set BridgePath :=
  {γ | ¬∃ (c : Plane) (r : ℝ), 0 ≤ r ∧ range γ ⊆ closedBall c r ∧ 2*r < a}

theorem fail_closed (a : ℝ) : IsClosed (Fail a) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro γ hγ
  simp only [Fail,mem_compl_iff,mem_setOf_eq,not_not] at hγ
  obtain ⟨c,r,hr,hs,h⟩ := hγ
  let d := (a-2*r)/4
  have hd : 0 < d := by unfold d; linarith
  refine ⟨d,hd,?_⟩
  intro δ hδ
  apply not_not.mpr
  refine ⟨c,r+d,by positivity,?_,by unfold d; linarith⟩
  rintro _ ⟨u,rfl⟩
  rw [mem_closedBall]
  have hdist : dist (δ u) (γ u) ≤ d :=
    ContinuousMap.dist_apply_le_dist u |>.trans (mem_ball.mp hδ).le
  have hbase := mem_closedBall.mp (hs (mem_range_self u))
  exact (dist_triangle _ (γ u) _).trans (by linarith)

def length (v : ℝ → Plane) (t : ℝ) := ∫ x in (0:ℝ)..t, ‖v x‖
def action (v : ℝ → Plane) := (∫ x in (0:ℝ)..1, ‖v x‖^2) / 4

variable {v : ℝ → Plane} {a : ℝ}

private lemma short_length (ha : 0 < a) (hv : IntervalIntegrable v volume 0 1)
    (he : IntervalIntegrable (fun t => ‖v t‖^2) volume 0 1) (h : action v < a^2) :
    length v 1 < 2*a := by
  have hc : IntervalIntegrable (fun _ : ℝ => 4*a^2) volume 0 1 := intervalIntegrable_const
  have hle : (∫ x in (0:ℝ)..1, (4*a)*‖v x‖) ≤
      ∫ x in (0:ℝ)..1, ‖v x‖^2 + 4*a^2 := by
    apply integral_mono_on zero_le_one (hv.norm.const_mul _) (he.add hc)
    intro x _
    linarith only [sq_nonneg (‖v x‖ - 2*a)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add he hc,intervalIntegral.integral_const,sub_zero,one_smul] at hle
  unfold length
  unfold action at h
  apply (mul_lt_mul_iff_right₀ (show 0 < 4*a by positivity)).mp
  linarith

private lemma cut_length (hv : IntervalIntegrable v volume 0 1) :
    ∃ u ∈ Icc (0:ℝ) 1, length v u = length v 1 / 2 := by
  have hc := continuousOn_primitive_interval' hv.norm (a:=0) (by simp)
  rw [uIcc_of_le zero_le_one] at hc
  have hp : 0 ≤ length v 1 := integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
  apply intermediate_value_Icc zero_le_one (show ContinuousOn (length v) (Icc 0 1) from hc)
  have h₀ : length v 0 = 0 := by simp [length]
  exact ⟨by linarith,by linarith⟩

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

private lemma chord_mid (x y : Plane) :
    dist x ((1/2:ℝ) • y) ≤ (‖x‖ + dist x y) / 2 := by
  rw [dist_eq_norm,dist_eq_norm,show x - (1/2:ℝ) • y =
    (1/2:ℝ) • (x + (x-y)) by module,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith only [norm_add_le x (x-y)]

/-- A loop outside every disk of diameter less than a must cost at
least a² in the action normalization of the heat semigroup. -/
theorem loop_action (ha : 0 < a) (γ : BridgePath) (hγ : γ ∈ Fail a)
    (hv : IntervalIntegrable v volume 0 1)
    (he : IntervalIntegrable (fun t => ‖v t‖^2) volume 0 1)
    (hpath : ∀ t, γ t = ∫ x in (0:ℝ)..t.val, v x) (hend : (∫ x in (0:ℝ)..1, v x) = 0) :
    a^2 ≤ action v := by
  by_contra! h
  have hlen := short_length ha hv he h
  obtain ⟨u,hu,half⟩ := cut_length hv
  have hpos : 0 ≤ length v 1 := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => norm_nonneg _)
  apply hγ
  refine ⟨(1/2:ℝ) • (∫ x in (0:ℝ)..u, v x),length v 1 / 4,
    by positivity,?_,by linarith⟩
  rintro _ ⟨t,rfl⟩
  rw [mem_closedBall,hpath t]
  refine (chord_mid _ _).trans ?_
  rcases le_total t.val u with h₁|h₁
  · have h₂ : ‖∫ x in (0:ℝ)..t.val, v x‖ ≤ length v t.val :=
      intervalIntegral.norm_integral_le_integral_norm t.property.1
    have h₃ := chord_le hv t.property hu h₁
    rw [dist_comm] at h₃
    linarith only [half,h₂,h₃]
  · have h₂ := chord_le hv t.property (t:=1) (by simp) t.property.2
    rw [hend,dist_zero_left] at h₂
    have h₃ := chord_le hv hu t.property h₁
    linarith only [half,h₂,h₃]

end Polygon.CornerRate
