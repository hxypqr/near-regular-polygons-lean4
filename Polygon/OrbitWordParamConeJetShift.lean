import Polygon.OrbitWordParamConeJetSum

/-! # Recentring the geometric images at the tip time, without moving endpoints -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open Sector
open Hexagon.Packet.Front (tail)

namespace Jet
variable {z : Rays} {J : Finset ℤ}

def slide (W : Slab) (J : Finset ℤ) (M : ℝ) (z : Rays) (v : ℝ) :=
  imageSum W J z (z.2.1+z.2.2-M+v)

lemma shifted {M : ℝ} (hl : Legal z.1) (hr : 0 < z.2.1) (hs : 0 < z.2.2)
    (hg : ∀ j, visible z j → j ∈ J ∧ distanceAt z j < W.lo) (hM : z.2.1+z.2.2 ≤ M)
    (p h T : ℝ) :
    W.reflected z h p T = phase (p/h*(z.2.1+z.2.2-T)) *
      (phase (-(p/h)*M) * tail (slide W J M z) (M+W.hi) (p/h)) := by
  have hd : 0 ≤ M+W.hi := by linarith [W.pos,W.ordered]
  let c := z.2.1+z.2.2-M
  rw [reflected_sum hl hr hs hg,
    ←integral_add_left_eq_self (fun r => imageSum W J z r * phase (p/h*(r-T))) c,
    tail,intervalIntegral.integral_of_le hd,←integral_const_mul,←integral_const_mul]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc (0:ℝ) (M+W.hi))]
  · apply integral_congr_ae
    filter_upwards with v
    unfold slide
    have he : p/h*(c+v-T) = p/h*(z.2.1+z.2.2-T) + (-(p/h)*M + p/h*v) := by
      unfold c;ring
    rw [he,phase_add,phase_add]
    unfold c
    ring
  intro v hv
  have hv' : c+v ∉ Ioo W.lo W.hi := by
    intro e
    unfold c at e
    exact hv ⟨by linarith [e.1,W.pos],by linarith [e.2]⟩
  rw [(sum_zero (z:=z) hv' J).eq_of_nhds,zero_mul]

lemma slide_smooth (hl : Legal z.1) (hr : 0 < z.2.1) (hs : 0 < z.2.2)
    (hg : ∀ j, visible z j → distanceAt z j < W.lo) (J : Finset ℤ) (M v : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (slide W J M)) (z,v) :=
  (sum_smooth hl hr hs hg J (z.2.1+z.2.2-M+v)).comp (z,v)
    (f:=fun w : Rays × ℝ => (w.1,w.1.2.1+w.1.2.2-M+w.2)) (by fun_prop)

lemma slide_zero (hr : 0 < z.2.1) (hs : 0 < z.2.2) {M : ℝ} (hM : z.2.1+z.2.2 ≤ M)
    (W : Slab) (J : Finset ℤ) :
    (slide W J M z =ᶠ[𝓝 0] fun _ => 0) ∧
      slide W J M z =ᶠ[𝓝 (M+W.hi)] fun _ => 0 := by
  have he : Continuous (fun v => z.2.1+z.2.2-M+v) := by fun_prop
  have hv (t : ℝ) (ht : z.2.1+z.2.2-M+t ∉ Ioo W.lo W.hi) :
      slide W J M z =ᶠ[𝓝 t] fun _ => 0 :=
    (he.tendsto t).eventually (sum_zero (z:=z) ht J)
  exact ⟨hv _ (fun h => by linarith [h.1,W.pos]),hv _ (fun h => by linarith [h.2])⟩

end Jet

end Polygon.Transfer.NormalForm.Cone.Slab
