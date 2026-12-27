import Polygon.CapacityHelmCore
import Polygon.CapacityHelmField
import Polygon.CapacityHelmComparison

/-! Nondegeneracy of the ground factor and a regular chart in each
uniform flat wall patch. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set Capacity.Dirichlet
open scoped ContDiff NNReal RealInnerProductSpace

variable {K : Body} {p x v : Plane} {L : ℝ≥0} {M m ρ : ℝ} {f w : Plane → ℝ}

def baseCost (m ρ : ℝ) := m * exp (-2) / (ρ/4)

lemma Wall.lower (W : Wall K x v ρ) (hρ : 0 < ρ) (hw : Mode K w L M)
    (hp : ∀ p ∈ interior K.pts, 0 < w p)
    (hm : 0 < m) (hl : Lower K (ρ/16) w m)
    {q : Plane} (hq : q ∈ strip K x ρ) :
    baseCost m ρ * (-offset v x q) ≤ w q := by
  let z := tangentCenter x v q ρ
  have hr : 0 < ρ/4 := by positivity
  obtain ⟨hd,hi⟩ := W.tangent hq
  have hn (p : Plane) (_ : p ∈ closedBall z (ρ/4)) : 0 ≤ w p := by
    by_cases h : p ∈ interior K.pts
    · exact (hp p h).le
    exact (hw.zero _ h).ge
  have hc (p : Plane) (hb : p ∈ closedBall z (3*(ρ/4)/4)) : m ≤ w p := by
    apply hl
    intro y hy
    apply hi
    rw [mem_ball]
    change dist y z < _
    linarith [mem_ball.mp hy,mem_closedBall.mp hb,dist_triangle y p z]
  have hh : q ∈ closedBall z (ρ/4) := by
    rw [mem_closedBall]
    change dist q (tangentCenter x v q ρ) ≤ _
    linarith [(W.depth hq).1]
  have he := linear_lower hr hm hw.lip.continuous.continuousOn
    (fun p hp' => hw.super hp p (hi hp')) hn hc hh
  rw [show dist q z = _ from hd,sub_add_cancel_left] at he
  exact he

theorem Wall.chart (W : Wall K x v ρ) (hρ : 0 < ρ) (hf : Mode K f L M) (hw : Mode K w L M)
    (hp : ∀ p ∈ interior K.pts, 0 < w p)
    (hm : 0 < m) (hl : Lower K (ρ/16) w m)
    (hq : p ∈ strip K x ρ) :
    RegularChart f w p (baseCost m ρ) (fieldCost L M ρ) := by
  obtain ⟨U,hU⟩ := W.factor hρ hf
  obtain ⟨V,hV⟩ := W.factor hρ hw
  refine ⟨strip K x ρ,normalMean U,normalMean V,offset v x,
    (isOpen_interior.inter isOpen_ball).mem_nhds hq,hU.mean_lip,hV.mean_lip,?_⟩
  intro q hq'
  have ho := (W.depth hq').1
  refine ⟨(neg_pos.mp ho).ne,hU.factor hq',hV.factor hq',hU.mean_bound hq',
    hV.mean_bound hq',?_⟩
  have hh := W.lower hρ hw hp hm hl hq'
  rw [hV.factor hq'] at hh
  have hl' : baseCost m ρ ≤ -normalMean V q := by
    apply le_of_mul_le_mul_right _ ho
    rw [neg_mul_neg,mul_comm (normalMean V q)]
    exact hh
  exact hl'.trans (neg_le_abs _)

end Polygon.Strict.Helm
