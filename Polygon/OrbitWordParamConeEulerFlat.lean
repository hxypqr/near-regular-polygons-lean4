import Polygon.OrbitWordParamConePlanarBounds

/-! # Compact radial support preserved by radial and distance derivatives -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Panel

def Flat (b : ℝ) (u : Coeff) := ∀ D : ℝ, 0 < D →
  Function.uncurry u =ᶠ[𝓝 (b,D)] fun _ => 0

variable {u v : Coeff}

lemma Flat.slope (hu : Flat b u) : Flat b (slope u) := by
  intro D hD
  filter_upwards [(hu D hD).eventually_nhds] with z hz
  have hh : u z.1 =ᶠ[𝓝 z.2] fun _ => 0 :=
    (show Function.uncurry u =ᶠ[𝓝 (z.1,z.2)] fun _ => 0 from hz).comp_tendsto
      (tendsto_const_nhds.prodMk_nhds tendsto_id)
  change deriv (u z.1) z.2 = 0
  rw [hh.deriv_eq,deriv_const]

lemma Flat.tangent (hu : Flat b u) : Flat b (tangent u) := by
  intro D hD
  filter_upwards [(hu D hD).eventually_nhds] with z hz
  have hh : (fun y => u y z.2) =ᶠ[𝓝 z.1] fun _ => 0 :=
    (show Function.uncurry u =ᶠ[𝓝 (z.1,z.2)] fun _ => 0 from hz).comp_tendsto
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  change deriv (fun y => u y z.2) z.1 = 0
  rw [hh.deriv_eq,deriv_const]

def shift (c : ℝ) (u : Coeff) : Coeff :=
  fun t D => (c:ℂ) * u t D - (t:ℂ) * tangent u t D / 2

lemma Flat.shift (hu : Flat b u) (c : ℝ) : Flat b (shift c u) := by
  intro D hD
  filter_upwards [hu D hD,hu.tangent D hD] with z hz he
  change u z.1 z.2 = 0 at hz
  change Panel.tangent u z.1 z.2 = 0 at he
  simp only [Function.uncurry,Panel.shift,hz,he,mul_zero,zero_div,sub_zero]

lemma Smooth.shift (hu : Smooth b u) (c : ℝ) : Smooth b (shift c u) := by
  intro z hz
  have h₁ := hu z hz
  have h₂ := hu.tangent z hz
  have ht : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1:ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z (f:=Prod.fst) contDiffAt_fst
  exact (contDiffAt_const.mul h₁).sub ((ht.mul h₂).div_const _)

lemma flat_strip (W : Slab) (D : ℝ) (hD : 0 < D) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (√W.hi,D), W.strip (z.2+z.1^2) = 0 ∧
      deriv W.strip (z.2+z.1^2) = 0 := by
  have hh : W.hi < D+(√W.hi)^2 := by rw [sq_sqrt (W.pos.le.trans W.ordered)];linarith
  have hc : Continuous (fun z : ℝ × ℝ => z.2+z.1^2) := by fun_prop
  filter_upwards [(hc.tendsto (√W.hi,D)).eventually (eventually_gt_nhds hh)] with z hz
  have hu := W.strip_outside (t:=z.2+z.1^2) (fun h => not_lt.mpr h.2 hz)
  exact ⟨hu.eq_of_nhds,hu.deriv_eq.trans (deriv_const _ _)⟩

lemma flatA (W : Slab) : Flat (√W.hi) W.slowA := by
  intro D hD
  filter_upwards [flat_strip W D hD] with z hz
  simp only [Function.uncurry,slowA,hz.2,neg_zero,zero_mul]

lemma flatB (W : Slab) : Flat (√W.hi) W.slowB := by
  intro D hD
  filter_upwards [flat_strip W D hD] with z hz
  simp only [Function.uncurry,slowB,hz.1,mul_zero,zero_mul]

end Slab.Panel


end Polygon.Transfer.NormalForm.Cone
