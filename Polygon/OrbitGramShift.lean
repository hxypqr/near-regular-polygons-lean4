import Polygon.OrbitGramFibre

/-! # Removing the singular parameter from a moving phase -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
open scoped ContDiff
variable {k : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Drift
variable {φ : ℝ × X → ℝ} {U : Set (ℝ × X)}

def sample (φ : ℝ × X → ℝ) (z : ℝ × X) (t : ℝ) :=
  fderiv ℝ φ (t * z.1,z.2) (1,0)

def shift (φ : ℝ × X → ℝ) (z : ℝ × X) :=
  ∫ t in Icc (0:ℝ) 1, sample φ z t

omit [FiniteDimensional ℝ X] in
lemma sample_smooth (z : ℝ × X) (t : ℝ) (ha : ContDiffAt ℝ ∞ φ (t * z.1,z.2)) :
    ContDiffAt ℝ ∞ (Function.uncurry (sample φ)) (z,t) :=
  ((ha.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).comp (z,t)
    (show ContDiffAt ℝ ∞ (fun w : (ℝ × X) × ℝ => (w.2 * w.1.1,w.1.2)) (z,t) by
      fun_prop)).clm_apply contDiffAt_const

theorem smooth (ho : IsOpen U)
    (ha : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ φ (t * z.1,z.2)) :
    ContDiffOn ℝ ∞ (shift φ) U :=
  Fibre.smooth_integral isCompact_Icc ho fun _ hz => sample_smooth _ _ (ha _ hz.1 _ hz.2)

omit [FiniteDimensional ℝ X] in
theorem difference (z : ℝ × X) (ha : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ φ (t * z.1,z.2)) :
    φ z - φ (0,z.2) = z.1 * shift φ z := by
  let c := fun t : ℝ => (t * z.1,z.2)
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (φ ∘ c) (z.1 * sample φ z t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hc : HasDerivAt c (z.1 • ((1,0) : ℝ × X)) t := by
      simpa using ((hasDerivAt_id' t).mul_const z.1).prodMk (hasDerivAt_const t z.2)
    have hh : DifferentiableAt ℝ φ (c t) := (ha _ ht).differentiableAt (by simp)
    simpa only [map_smul,smul_eq_mul,sample,c] using hh.hasFDerivAt.comp_hasDerivAt t hc
  have hi : ContinuousOn (fun t => z.1 * sample φ z t) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul fun t ht => ((sample_smooth z t (ha t ht)).continuousAt.comp
      (f:=fun t => (z,t)) (by fun_prop)).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at he
  simpa only [Function.comp_apply,c,one_mul,zero_mul,Prod.mk.eta,shift] using he.symm

end Drift

end Polygon.Transfer.NormalForm.Sectors.Longitudinal

