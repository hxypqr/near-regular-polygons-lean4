import Polygon.BridgeSphericalStep
import Polygon.BridgePolar
import Polygon.OrbitSectorGrid
import Polygon.OrbitSectorLebesgue

/-! # Spherical averaging intertwines the radial and killed kernels

The argument inserts any earliest observation, disintegrates its
position in spherical coordinates, and applies the identity on the
remaining time interval. -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

open CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma average_step (c : Scalar.Cut) {h : ℝ} (hh : 0 < h) (x : Space) (b : ℝ)
    (I : Finset Time) {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    average h x b (insert c.point (I.image c.after)) S =
      ∫ r in Ioi (0:ℝ) ∩ S c.point, r^2 * ∫ u : Unit, Radial.g (h*c.a) (x-r • u.val) *
        average (h*c.b) (r • u.val) b I (S ∘ c.after) ∂surface := by
  let A := {w : Space | ‖w‖ ∈ S c.point}
  let F := pairStep c h x b I S
  have hi : Integrable F (surface.prod (volume.restrict A)) :=
    pair_integrable c hh x b I hm _ Measure.restrict_le_self
  have he : average h x b (insert c.point (I.image c.after)) S =
      ∫ w in A, ∫ u, F (u,w) ∂surface := by
    rw [← integral_prod_symm _ hi,integral_prod _ hi]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    exact Radial.recurse_real c hh x (b • u.val) I hm
  rw [he,polar_on (hm c.point) hi.integral_prod_right]
  refine setIntegral_congr_fun (measurableSet_Ioi.inter (hm c.point)) fun r _ => ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [F,pairStep,average]
  rw [integral_const_mul]

def Identity (I : Finset Time) : Prop :=
  ∀ {h a b : ℝ}, 0 < h → 0 < a → 0 < b → ∀ x : Space, ‖x‖ = a →
    ∀ S : Time → Set ℝ, (∀ t, MeasurableSet (S t)) →
    a*b * average h x b I S = Scalar.g h (a-b) * Scalar.loops.real (Scalar.events h a b I S)

lemma empty_identity : Identity ∅ := by
  intro h a b hh ha hb x hx S hm
  rw [Scalar.measure_empty hh ha hb,Scalar.reflect]
  simpa only [average,Radial.measure_empty,mul_one] using shell_any ha hb hh hx

lemma identity_step (c : Scalar.Cut) (I : Finset Time) (ih : Identity I) :
    Identity (insert c.point (I.image c.after)) := by
  intro h a b hh ha hb x hx S hm
  rw [average_step c hh x b I hm,Scalar.recurse_real c hh ha I hm,← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_Ioi.inter (hm c.point))
  intro r hr
  have hp : 0 < r := hr.1
  let k := Scalar.g (h*c.b) (r-b) * Scalar.loops.real (Scalar.events (h*c.b) r b I (S ∘ c.after))
  have hi (u : Unit) : r*b * average (h*c.b) (r • u.val) b I (S ∘ c.after) = k :=
    ih (mul_pos hh c.hb) hp hb _ (by
      rw [norm_smul,mem_sphere_zero_iff_norm.mp u.property,Real.norm_of_nonneg hp.le,mul_one])
      _ (fun t => hm _)
  dsimp only
  rw [← shell_any ha hp (mul_pos hh c.ha) hx,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  linear_combination (a*r*Radial.g (h*c.a) (x-r • u.val)) * hi u

theorem spherical_identity (I : Finset Time) (hi : ∀ t ∈ I, t ∈ Ioo start finish) :
    Identity I := grid_induction (P := Identity) (@empty_identity)
      (fun c J _ => identity_step c J) I hi

end Polygon.Hinge.Tent.FourBridge.Spherical
