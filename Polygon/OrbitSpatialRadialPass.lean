import Polygon.OrbitSpatialRadialWindow

/-! # Reduction of the rescaled radial phase to the two-leg nonstationary estimate -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


abbrev Marked := Profile × Plane × Plane
def pMark (w : Marked) := p w.1
def qMark (w : Marked) := q w.1

variable {z : Marked} {d : ℝ}

def rayLeg (a : Marked → Coeff) (d : ℝ) (w : Marked) (t : ℝ) :=
  distanceAt (a w) (tick d t)

lemma ray_regular {S : Set Marked} (a : Marked → Coeff) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ w ∈ S, ∀ t ∈ Icc (0:ℝ) 1, 0 < squareAt (a w) (tick d t)) :
    Cone.Slab.Slice.Regular S (rayLeg a d) := by
  intro x hx
  change ContDiffAt ℝ ∞ (fun y : Marked × ℝ => √(squareAt (a y.1) (tick d y.2))) x
  apply ContDiffAt.sqrt
  · unfold squareAt tick
    fun_prop
  exact (hp _ hx.1 _ hx.2).ne'

lemma ray_deriv (a : Marked → Coeff) (u : ℝ)
    (ha : 0 < squareAt (a z) (tick d u)) :
    deriv (rayLeg a d z) u = speed (a z) (tick d u) * (2*d) := by
  have hd : HasDerivAt (tick d) (2*d) u := by
    have hi := ((hasDerivAt_id' u).const_mul (2*d)).sub_const d
    rw [mul_one] at hi
    exact hi
  exact ((radial_derivative _ _ ha).comp u hd).deriv

def fstLeg (w : Marked) := w.1.1
def sndLeg (w : Marked) := w.1.2.1

theorem ray_pass (hz : Transverse z.1 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Ioc (0:ℝ) ε, ∀ (W V : Slab) (f : Marked → ℝ → ℂ),
      Cone.Slab.Slice.Regular (closedBall z ε) f →
      (∀ w ∈ closedBall z ε, ∀ t ∈ ({0,1} : Set ℝ), f w =ᶠ[𝓝 t] fun _ => 0) →
      ∀ (T : ℝ) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ w ∈ closedBall z ε,
        ‖pass W V (rayLeg fstLeg d) (rayLeg sndLeg d) pMark qMark f T h w‖ ≤ C*h^k := by
  obtain ⟨ε,hε,he⟩ := hz.window
  refine ⟨ε,hε,fun d hd W V f hf h₀ T k => ?_⟩
  have hv (w : Marked) (hw : w ∈ closedBall z ε) := he d hd w.1 (mem_closedBall.mpr
    ((le_max_left _ _).trans (show max (dist w.1 z.1) (dist w.2 z.2) ≤ ε by
      simpa only [mem_closedBall,Prod.dist_eq] using hw)))
  refine planar_pass (p:=pMark) (q:=qMark) W V (isCompact_closedBall z ε)
    (ray_regular fstLeg (by unfold fstLeg; fun_prop) (fun w hw t ht => (hv w hw t ht).1))
    (ray_regular sndLeg (by unfold sndLeg; fun_prop) (fun w hw t ht => (hv w hw t ht).2.1))
    (fun w hw t ht => sqrt_pos.mpr (hv w hw t ht).1)
    (fun w hw t ht => sqrt_pos.mpr (hv w hw t ht).2.1)
    (fun _ _ => by unfold pMark p; fun_prop) (fun _ _ => by unfold qMark q; fun_prop)
    (fun w hw => (hv w hw 0 ⟨le_rfl,zero_le_one⟩).2.2.1)
    (fun w hw => (hv w hw 0 ⟨le_rfl,zero_le_one⟩).2.2.2.1)
    hf h₀ ?_ T k
  intro w hw t ht
  have hg := hv w hw t ht
  rw [opposite, ray_deriv fstLeg t hg.1,ray_deriv sndLeg t hg.2.1,
    ← mul_assoc (pMark w),← mul_assoc (qMark w),← add_mul]
  exact mul_ne_zero hg.2.2.2.2 (mul_ne_zero two_ne_zero hd.1.ne')

end Polygon.Transfer.NormalForm.Sectors.Radial
