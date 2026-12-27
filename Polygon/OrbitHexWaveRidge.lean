import Polygon.OrbitHexWaveSchur

/-! Angular strips of width a, with a radial profile at scale h.
The polar density is incorporated into the local isometries. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory Tail Filter
open scoped InnerProductSpace

abbrev Point := ℝ × ℝ

structure Profile (C : ℝ) where
  f : ℝ → ℝ
  small : ∀ t, f t ∈ Set.Icc (0:ℝ) 1
  integ : Integrable f
  mass : ∫ t, f t ≤ C

structure Strip (C a : ℝ) where
  radial : Profile C
  angle : Profile (C*a)

variable {h a C : ℝ} {K : Point → Point → ℂ}

def Strip.weight (U : Strip C a) (x : Point) := U.radial.f x.1 * U.angle.f x.2

lemma Strip.small (U : Strip C a) (x : Point) : U.weight x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hr,hR⟩ := U.radial.small x.1
  obtain ⟨ha,hA⟩ := U.angle.small x.2
  exact ⟨mul_nonneg hr ha,(mul_le_of_le_one_right hr hA).trans hR⟩

lemma Strip.integ (U : Strip C a) : Integrable U.weight :=
  U.radial.integ.mul_prod U.angle.integ

lemma Strip.mass (U : Strip C a) (hc : 0 ≤ C) :
    (∫ x, U.weight x) ≤ C*(C*a) := by
  rw [Measure.volume_eq_prod,integral_prod (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) (f:=U.weight) U.integ]
  simp only [weight,integral_const_mul,integral_mul_const]
  exact mul_le_mul U.radial.mass U.angle.mass
    (integral_nonneg (fun t => (U.angle.small t).1)) hc

lemma Profile.scaled_integrable (w : Profile C) (hh : 0 < h) (x t : ℝ) :
    Integrable (fun r : ℝ => w.f ((x + r - t)/h)) := by
  have he (r : ℝ) : x + r - t = x - t + r := by ring
  simp_rw [he]
  exact (w.integ.comp_div hh.ne').comp_add_left _

lemma Profile.scaled_mass (w : Profile C) (hh : 0 < h) (x t : ℝ) :
    (∫ r : ℝ, w.f ((x + r - t)/h)) ≤ h * C := by
  have he (r : ℝ) : x + r - t = x - t + r := by ring
  simp_rw [he]
  rw [integral_add_left_eq_self (fun u => w.f (u/h)) (x - t),
    Measure.integral_comp_div,abs_of_pos hh,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left w.mass hh.le

structure Ridge (K : Point → Point → ℂ) (h a C : ℝ) where
  time : ℝ
  outgoing : Strip C a
  incoming : Strip C a
  decay : Profile C
  measurable : StronglyMeasurable (Function.uncurry K)
  physical : ∀ x y, ‖K x y‖ ≤ C / h * decay.f ((x.1+y.1-time)/h) *
    outgoing.weight x * incoming.weight y

namespace Ridge
variable (H : Ridge K h a C)

def swap : Ridge (fun x y => K y x) h a C where
  time := H.time
  outgoing := H.incoming
  incoming := H.outgoing
  decay := H.decay
  measurable := H.measurable.prod_swap
  physical x y := by
    rw [add_comm x.1 y.1,mul_right_comm]
    exact H.physical y x

lemma uniform (hh : 0 < h) (hc : 0 < C) (x y : Point) :
    ‖K x y‖ ≤ C / h * H.outgoing.weight x := by
  have hu := (H.decay.small ((x.1+y.1-H.time)/h))
  refine (H.physical x y).trans ((mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (by positivity) hu.1) (H.outgoing.small _).1)
      (H.incoming.small _).2).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hu.2)
    (H.outgoing.small _).1

include H in
lemma row (hh : 0 < h) (hc : 0 < C) (x : Point) :
    Integrable (fun y => ‖K x y‖) ∧ (∫ y, ‖K x y‖) ≤ C^3 * a := by
  let R := fun r : ℝ => H.decay.f ((x.1 + r - H.time)/h)
  have hr : Integrable R := H.decay.scaled_integrable hh x.1 H.time
  have hs : (∫ r, R r) ≤ h * C := H.decay.scaled_mass hh x.1 H.time
  let f := fun y : Point => C/h * (R y.1 * H.incoming.angle.f y.2)
  have hi : Integrable f := (hr.mul_prod H.incoming.angle.integ).const_mul _
  have he (y : Point) : ‖K x y‖ ≤ f y := by
    have hv : 0 ≤ R y.1 := (H.decay.small _).1
    have hu := H.outgoing.small x
    have hy := H.incoming.small y
    refine (H.physical x y).trans ?_
    change C/h * R y.1 * H.outgoing.weight x * H.incoming.weight y ≤
      C/h * (R y.1 * H.incoming.angle.f y.2)
    rw [← mul_assoc (C/h) (R y.1) (H.incoming.angle.f y.2)]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hu.2)
      (mul_le_of_le_one_left (H.incoming.angle.small _).1 (H.incoming.radial.small _).2)
      hy.1 (by positivity)
  have hm : StronglyMeasurable (K x) := H.measurable.of_uncurry_left
  have hg : Integrable (fun y => ‖K x y‖) :=
    hi.mono' hm.norm.aestronglyMeasurable
      (ae_of_all _ (fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact he y))
  refine ⟨hg,(integral_mono hg hi he).trans ?_⟩
  rw [Measure.volume_eq_prod,integral_prod (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) (f:=f) hi]
  simp only [f,integral_const_mul,integral_mul_const]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hs H.incoming.angle.mass
    (integral_nonneg (fun t => (H.incoming.angle.small t).1)) (by positivity))
      (by positivity)).trans (le_of_eq ?_)
  field_simp

end Ridge
end Polygon.Hexagon.Packet.Strict
