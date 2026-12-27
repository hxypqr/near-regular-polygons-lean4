import Polygon.OrbitWordParamConeLinePass

/-! # The direct planar pair in actual translated coordinates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
open scoped RealInnerProductSpace

abbrev Foci := Plane × Plane × Plane × ℝ × ℝ

def p₁ (z : Foci) := z.2.2.2.1
def p₂ (z : Foci) := z.2.2.2.2

def translated (x v : Plane) (t : ℝ) := x + (t-1/2) • v
def leftLeg (v : Plane) (z : Foci) (t : ℝ) := dist (translated z.1 v t) z.2.1
def rightLeg (v : Plane) (z : Foci) (t : ℝ) := dist (translated z.1 v t) z.2.2.1

def imbalance (z : Foci) :=
  (p₁ z / dist z.1 z.2.1) • (z.1-z.2.1) +
  (p₂ z / dist z.1 z.2.2.1) • (z.1-z.2.2.1)

def slide (v : Plane) (z : Foci) (t : ℝ) : Foci := (translated z.1 v t,z.2)

lemma leg_deriv (x y v : Plane) (t : ℝ) (hh : translated x v t ≠ y) :
    deriv (fun s => dist (translated x v s) y) t =
      inner ℝ (translated x v t - y) v / dist (translated x v t) y := by
  have ht : HasDerivAt (fun s => translated x v s - y) v t := by
    convert (((((hasDerivAt_id' t).sub_const ((1:ℝ)/2)).smul_const v).const_add x).sub_const y) using 1 <;> first | rfl | simp
  have hp : 0 < ‖translated x v t - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
  have he := (ht.norm_sq.sqrt (pow_ne_zero 2 hp.ne')).deriv
  simp only [sqrt_sq (norm_nonneg _)] at he
  simp only [dist_eq_norm]
  exact he.trans (by field_simp)

lemma leg_slope (z : Foci) (v : Plane) (t : ℝ)
    (hx : translated z.1 v t ≠ z.2.1) (hy : translated z.1 v t ≠ z.2.2.1) :
    opposite (leftLeg v) (rightLeg v) p₁ p₂ z t = inner ℝ (imbalance (slide v z t)) v := by
  unfold opposite leftLeg rightLeg
  rw [leg_deriv _ _ _ _ hx,leg_deriv _ _ _ _ hy]
  simp only [imbalance,slide,p₁,p₂,inner_add_left,real_inner_smul_left]
  ring

def Good (v : Plane) (z : Foci) :=
  z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2.1 ∧ p₁ z ≠ 0 ∧ p₂ z ≠ 0 ∧ inner ℝ (imbalance z) v ≠ 0

lemma Good.near {z : Foci} {v : Plane} (hg : Good v z) : ∀ᶠ w in 𝓝 z, Good v w := by
  obtain ⟨hx,hy,hp,hq,hg⟩ := hg
  have hp₁ : Continuous p₁ := by unfold p₁; fun_prop
  have hp₂ : Continuous p₂ := by unfold p₂; fun_prop
  have h₁ : Continuous (fun w : Foci => dist w.1 w.2.1) := by fun_prop
  have h₂ : Continuous (fun w : Foci => dist w.1 w.2.2.1) := by fun_prop
  have hm : ContinuousAt imbalance z :=
    ((hp₁.continuousAt.div h₁.continuousAt (dist_ne_zero.mpr hx)).smul (by fun_prop)).add
      ((hp₂.continuousAt.div h₂.continuousAt (dist_ne_zero.mpr hy)).smul (by fun_prop))
  have hc : ContinuousAt (fun w => inner ℝ (imbalance w) v) z := hm.inner continuousAt_const
  filter_upwards [(h₁.tendsto z).eventually (eventually_ne_nhds (dist_ne_zero.mpr hx)),
    (h₂.tendsto z).eventually (eventually_ne_nhds (dist_ne_zero.mpr hy)),
    (hp₁.tendsto z).eventually (eventually_ne_nhds hp),
    (hp₂.tendsto z).eventually (eventually_ne_nhds hq),
    hc.eventually (eventually_ne_nhds hg)] with w h₁ h₂ hp hq hv
  exact ⟨dist_ne_zero.mp h₁,dist_ne_zero.mp h₂,hp,hq,hv⟩

theorem Good.window {z : Foci} {v : Plane} (hg : Good v z) :
    ∃ d : ℝ, 0 < d ∧ ∀ w ∈ Metric.closedBall z d, ∀ t ∈ Icc (0:ℝ) 1,
      Good (d • v) (slide (d • v) w t) := by
  let J := fun p : Foci × ℝ => ((p.1.1 + p.2 • v),p.1.2)
  have hc : Continuous J := by unfold J; fun_prop
  have he : Tendsto J (𝓝 (z,0)) (𝓝 z) := by simpa [J] using hc.tendsto (z,0)
  obtain ⟨d,hd,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (he.eventually hg.near)
  refine ⟨d,hd,fun w hw t ht => ?_⟩
  have hh : (w,(t-1/2)*d) ∈ Metric.closedBall ((z,0) : Foci × ℝ) d := by
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hd]
    refine ⟨Metric.mem_closedBall.mp hw,mul_le_of_le_one_left hd.le ?_⟩
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have hv : Good v (slide (d • v) w t) := by
    simpa only [J,slide,translated,mul_smul] using (show Good v (J _) from h hh)
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,?_⟩
  rw [real_inner_smul_right]
  exact mul_ne_zero hd.ne' hv.2.2.2.2

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
