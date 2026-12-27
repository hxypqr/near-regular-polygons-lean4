import Polygon.OrbitWordParamConeJetScene

/-! # Smooth direct-image integrands even at a coincident reflected point -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open Sector
open scoped Classical

namespace Jet
variable {z : Rays} {j : ℤ}

lemma smooth_direct {t : ℝ} (hr : 0 < z.2.1) (hs : 0 < z.2.2) (ht : distanceAt z j < t) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun y => directField (distanceAt y j))) (z,t) := by
  let Y : Rays → ℝ := fun x =>
    x.2.1^2+x.2.2^2-2*x.2.1*x.2.2*cos (angleAt x j)
  have he (x : Rays) (ha : 0 < x.2.1) (hb : 0 < x.2.2) : Y x = distanceAt x j ^ 2 :=
    (imageDistance_sq ha hb _).symm
  have hh : 0 < t^2 - Y z := by
    rw [he z hr hs]
    have hn : 0 ≤ distanceAt z j := sqrt_nonneg _
    nlinarith
  let G := fun v : Rays × ℝ => Complex.ofRealCLM (1/(π*√(v.2^2-Y v.1)))
  have hg : ContDiffAt ℝ ∞ G (z,t) := by
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp (z,t)
    refine ContDiffAt.div contDiffAt_const (contDiffAt_const.mul
      ((show ContDiffAt ℝ ∞ (fun v : Rays × ℝ => v.2^2-Y v.1) (z,t)
        by unfold Y angleAt;fun_prop).sqrt hh.ne')) ?_
    exact (mul_pos pi_pos (sqrt_pos.mpr hh)).ne'
  apply hg.congr_of_eventuallyEq
  have ha : Continuous (fun v : Rays × ℝ => v.1.2.1) := by fun_prop
  have hb : Continuous (fun v : Rays × ℝ => v.1.2.2) := by fun_prop
  filter_upwards [(ha.tendsto (z,t)).eventually (eventually_gt_nhds hr),
    (hb.tendsto (z,t)).eventually (eventually_gt_nhds hs)] with v hv hw
  unfold G
  rw [he v.1 hv hw]
  rfl

def imageField (W : Slab) (j : ℤ) (x : Rays) (t : ℝ) :=
  if visible x j then deriv (directField (distanceAt x j)) t * W.windowWeight t else 0

lemma image_smooth (hl : Legal z.1) (hr : 0 < z.2.1) (hs : 0 < z.2.2)
    (hg : visible z j → distanceAt z j < W.lo) (t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (imageField W j)) (z,t) := by
  have he : |angleAt z j| ≠ π := by
    have hn := Legal.no_grazing (w:=z.1.1) (ψ:=z.1.2) hl j
    rw [imageAngle_eq hl.positive] at hn
    exact hn
  have hc : Continuous (fun w : Rays × ℝ => |angleAt w.1 j|) := by unfold angleAt; fun_prop
  rcases he.lt_or_gt with h | h
  · by_cases ht : t ∈ Ioo W.lo W.hi
    · have ha := partial_smooth (smooth_direct hr hs ((hg h).trans ht.1))
      apply (ha.mul (W.window_smooth.contDiffAt.comp (z,t)
        (f:=Prod.snd) contDiffAt_snd)).congr_of_eventuallyEq
      filter_upwards [(hc.tendsto (z,t)).eventually (eventually_lt_nhds h)] with v hv
      exact if_pos (show visible v.1 j from hv)
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (W.window_outside ht)] with v hv
    change W.windowWeight v.2 = 0 at hv
    simp only [Function.uncurry,imageField,hv,mul_zero,ite_self]
  apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(hc.tendsto (z,t)).eventually (eventually_gt_nhds h)] with v hv
  exact if_neg (show ¬visible v.1 j from (not_lt.mpr hv.le))

end Jet

end Polygon.Transfer.NormalForm.Cone.Slab
