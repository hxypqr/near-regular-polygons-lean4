import Polygon.BridgeProductCost
import Polygon.BridgeAction

/-! # Four-dimensional pinned large deviations from two planar laws -/
noncomputable section
namespace Polygon.CornerRate.Cameron
open Set MeasureTheory Filter Real Topology ProbabilityTheory ShapeRate Hinge.Tent
open scoped RealInnerProductSpace
attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {μ : Measure BridgePath} [IsGaussian μ]

/-- Pin both endpoints even for exceptional input paths. -/
def loop (γ : BridgePath) : BridgePath :=
  ⟨fun u => pin γ u - (1-u.val) • γ start, by fun_prop⟩

lemma loop_start (γ : BridgePath) : loop γ start = 0 := by simp [loop,pin,start]
lemma loop_finish (γ : BridgePath) : loop γ finish = 0 := by simp [loop,pin,finish,endpoint]
lemma loop_eq {γ : BridgePath} (h : γ start = 0) : loop γ = pin γ := by
  ext t : 1
  simp [loop,h]

lemma loop_continuous : Continuous loop := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : BridgePath × Time => pin z.1 z.2 - (1-z.2.val) • z.1 start)
  have := continuous_pin
  fun_prop

lemma loop_scale (γ : BridgePath) (s : ℝ) : loop (s • γ) = s • loop γ := by
  ext u : 1
  simp only [loop,pin_scale,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_sub,
    smul_comm (1-u.val) s]

lemma lift_velocity (hk : Kernel μ) {d : ℝ} (hd : 0 < d) {γ : BridgePath}
    (h : ¬∃ A, γ ∈ Tight.witness μ d A) :
    ∃ v : ℝ → Plane, Lift (loop γ) v ∧ Hinge.Tent.action v ≤ d := by
  obtain ⟨v,hv,he⟩ := velocity hk hd h
  have rep := represented he
  obtain ⟨hi,hj⟩ := interval v
  let c := γ endpoint
  have hc : (∫ x in (0:ℝ)..1, v x) = c := (rep endpoint).symm
  obtain ⟨he',hcost⟩ := subtract_endpoint hi hj hc
  refine ⟨fun x => v x - c,⟨hi.sub intervalIntegrable_const,he',?_,loop_finish γ⟩,?_⟩
  · intro t
    have hzero : γ start = 0 := by rw [rep];simp [start]
    have ht := hi.mono_set (c:=0) (d:=t.val)
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (by simp) t.property)
    rw [loop_eq hzero,intervalIntegral.integral_sub ht intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,← rep t]
    rfl
  · change CornerRate.action (fun x => v x - c) ≤ d
    rw [hcost]
    exact (sub_le_self _ (by positivity)).trans ((action_le v).trans (by
      nlinarith [Real.sq_sqrt hd.le,norm_nonneg v]))

abbrev DoublePath := BridgePath × BridgePath

theorem double_upper (hm : (∫ x, id x ∂μ) = 0) (hk : Kernel μ)
    {F : Set DoublePath} (hf : IsClosed F)
    {b d : ℝ} (hb : 0 < b) (hbd : b < d)
    (h : ∀ p ∈ F, ∀ u v : ℝ → Plane, Lift (loop p.1) u → Lift (loop p.2) v →
      d ≤ Hinge.Tent.action u + Hinge.Tent.action v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (μ.prod μ).real {p | √(2*t) • p ∈ F} ≤ exp (-b/t) := by
  obtain ⟨c,hbc,hcd⟩ := exists_between hbd
  refine Tight.closed_upper (Tight.centered_prod hm) hf hb hbc ?_
  rintro ⟨x,y⟩ hp
  by_contra hno
  obtain ⟨r,hr,hr',hx,hy⟩ := Tight.split_cost hno
  let δ := (d-c)/3
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨u,hu,hu'⟩ := lift_velocity hk (show 0 < r + δ by linarith) (γ := x) (by
    rintro ⟨A,hA⟩
    exact hx ⟨A,lt_trans (add_lt_add_left (lt_add_of_pos_right r hδ) _) hA⟩)
  obtain ⟨v,hv,hv'⟩ := lift_velocity hk (show 0 < c-r + δ by linarith) (γ := y) (by
    rintro ⟨A,hA⟩
    exact hy ⟨A,lt_trans (add_lt_add_left (lt_add_of_pos_right (c-r) hδ) _) hA⟩)
  have hl := h (x,y) hp u v hu hv
  unfold δ at hu' hv'
  linarith

end Polygon.CornerRate.Cameron
