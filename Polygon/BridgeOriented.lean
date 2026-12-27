import Polygon.BridgeSideValues
import Polygon.OrbitAngleRotation

/-! # Pinned coordinates along a side

The normal coordinate is written as height minus a standard scalar
bridge. The horizontal coordinate increases along the given side. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

variable {n : ℕ} [NeZero n] {R : Body}

def vertical (ε : ℝ) (γ : RPath) : Curve := ContinuousMap.const _ ε - scalarLoop γ

def oriented (n : ℕ) (p : Construction.Pair) :=
  Angle.rotate (-(π/n)) p.swap

lemma oriented_law (n : ℕ) : MeasurePreserving (oriented n) standard standard :=
  (Angle.rotation_preserving _).comp (Measure.measurePreserving_swap (μ := standardReal) (ν := standardReal))

lemma oriented_pin (n : ℕ) [NeZero n] (p : Construction.Pair) (h : planar p start = 0) (u : Time) :
    pin (planar (oriented n p)) u =
      scalarLoop p.1 u • Chord.forward n + scalarLoop p.2 u • Contact.normal n 0 := by
  have h₀ : p.1 start = 0 := by simpa [planar_apply,xy_zero] using congrArg (fun z => z 0) h
  have h₁ : p.2 start = 0 := by simpa [planar_apply,xy_one] using congrArg (fun z => z 1) h
  change planar (oriented n p) u - u.val • planar (oriented n p) finish = _
  ext j
  fin_cases j <;>
    simp [oriented,Chord.forward,Chord.normal0,Tangential.ray,Angle.rotate,
      ContinuousLinearMap.rotation_apply,planar_apply,xy_zero,xy_one,
      scalarLoop_apply,h₀,h₁,cos_add_pi_div_two,sin_add_pi_div_two] <;> ring

lemma side_coordinates (n : ℕ) [NeZero n] (s r h : ℝ) (hh : 0 < h)
    (p : Construction.Pair) (h₀ : planar p start = 0) (u : Time) :
    Chord.point n s r + h • pin (planar (oriented n p)) u =
      Chord.point n (s+h*scalarLoop p.1 u) (h*vertical (r/h) p.2 u) := by
  rw [oriented_pin n p h₀ u]
  have he : h*vertical (r/h) p.2 u = r - h*scalarLoop p.2 u := by
    change h*(r/h - _) = _
    rw [mul_sub,mul_div_cancel₀ _ hh.ne']
  rw [he,Chord.point,Chord.point]
  module

def Above (ε : ℝ) (A : Set (Curve × Curve)) : Set Construction.Pair :=
  {p | peak (scalarLoop p.2) < ε ∧ (scalarLoop p.1,vertical ε p.2) ∈ A}

def height (ε : ℝ) (p : Ω) := radial axis (direction ε p) ε (Z p.1)

def Conditioned : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : Set (Curve × Curve), MeasurableSet A →
    standard.real (Above ε A) =
      (1-exp (-2*ε^2)) * measure.real {p | (b p.1,height ε p) ∈ A}

lemma strict_peak (f : Curve) (x : ℝ) : peak f < x ↔ ∀ t, f t < x := by
  constructor
  · intro h t
    exact ((attained f).2 (mem_range_self t)).trans_lt h
  obtain ⟨u,hu⟩ := (attained f).1
  exact fun h => hu ▸ h u

lemma above_iff (hn : 3 ≤ n) (hR : Regular n R) {s r t : ℝ} (ht : 0 < t)
    (p : Construction.Pair) (h₀ : planar p start = 0) :
    oriented n p ∈ Kernel.survives R t (Chord.point n s r) (Chord.point n s r) ↔
    p ∈ Above (r/√(2*t)) (survivalSet n (√(2*t)) s) := by
  have hh : 0 < √(2*t) := by positivity
  have he (x y : ℝ) : Chord.point n x y ∈ interior R.pts ↔
      0 < y ∧ Chord.point n x y ∈ strip n := by
    rw [Chord.inside hn hR,← Chord.base_iff hn x y,strip,mem_iInter]
    exact ⟨fun h => ⟨h 0,fun i => h i.val⟩,fun h i =>
      by by_cases hi : i = 0
         · exact hi.symm ▸ h.1
         · exact h.2 ⟨i,hi⟩⟩
  simp only [Kernel.survives,Above,survivalSet,mem_setOf_eq,sub_self,smul_zero,
    add_zero,side_coordinates n s r _ hh p h₀,he,strict_peak,← forall_and]
  apply forall_congr'
  intro u
  rw [mul_pos_iff_of_pos_left hh]
  change 0 < r / √(2*t) - scalarLoop p.2 u ∧ _ ↔ _
  rw [sub_pos]

theorem Conditioned.comparison (h : Conditioned) (hn : 3 ≤ n) (hR : Regular n R) :
    SideKernel.BridgeComparison n R := by
  intro s _ _
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  intro t ht
  let x := Chord.point n s r
  have hm : MeasurableSet (Kernel.survives R t x x) :=
    ((Kernel.open_survives R t).preimage (continuous_const.prodMk continuous_id :
      Continuous fun p : Construction.Pair => ((x,x), p))).measurableSet
  have he : (-2:ℝ)*(r/√(2*t))^2 = -(r^2/t) := by
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
  have a := h (r/√(2*t)) (by positivity) (survivalSet n (√(2*t)) s)
    (survival_open _ _ _).measurableSet
  rw [he] at a
  refine Eq.trans ?_ a
  rw [← (oriented_law n).measureReal_preimage hm.nullMeasurableSet]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [(standardBrownian Kernel.heat_diagonal).wiener.start] with p hp
  exact propext (above_iff hn hR ht p hp)

end Polygon.Hinge.Tent.FourBridge
