import Polygon.CornerRateKernelIdentification

/-! The candidate killed kernel is the free Gaussian density times
survival of the pinned path interpolated between the two endpoints.
Only its Dirichlet heat equation, initial condition and spatial
continuity are left to analytic input. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Erosion

def survives (K : Body) (t : ℝ) (x y : Plane) : Set Construction.Pair :=
  {p | ∀ u : Motion.Time,
    x + u.val • (y-x) + √(2*t) • pin (planar p) u ∈ interior K.pts}

def killed (K : Body) (t : ℝ) (x y : Plane) :=
  exp (-(dist x y)^2/(4*t)) / (4*π*t) * standard.real (survives K t x y)

lemma outside (K : Body) (t : ℝ) (x y : Plane) (hy : y ∉ K.pts) :
    killed K t x y = 0 := by
  have he : survives K t x y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have h := hp endpoint
    have hz : pin (planar p) endpoint = 0 := by
      change planar p endpoint - (1:ℝ) • planar p endpoint = 0
      simp
    rw [hz,smul_zero,add_zero,show endpoint.val = 1 from rfl,one_smul,
      add_comm,sub_add_cancel] at h
    exact hy (interior_subset h)
  simp [killed,he]

lemma upper (K : Body) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    ‖killed K t x y‖ ≤ 1/(4*π*t) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  have h : standard.real (survives K t x y) ≤ 1 := by simp
  unfold killed
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
  refine (mul_le_of_le_one_right (by positivity) h).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

lemma identify (K : Body) {s : ℝ} (hs : 0 < s) (x : Plane) :
    stay K s x = 4*π*(s^2/2)*killed K (s^2/2) x x := by
  have he : survives K (s^2/2) x x = {ω | x ∈ erode (interior K.pts) s
      (Cameron.trace planar ω)} := by
    ext p
    simp only [survives,Cameron.trace,erode,mem_setOf_eq,sub_self,smul_zero,add_zero,
      show 2*(s^2/2) = s^2 by ring,sqrt_sq hs.le]
    constructor
    · rintro h _ ⟨u,rfl⟩
      exact h u
    · exact fun h u => h _ (mem_range_self u)
  rw [killed,he,dist_self]
  simp only [stay,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    neg_zero,zero_div,exp_zero,one_div]
  rw [mul_inv_cancel_left₀ (by positivity)]

end Polygon.CornerRate.Kernel
