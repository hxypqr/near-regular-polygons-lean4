import Polygon.OrbitWordParamConeJetPacketFold
import Polygon.OrbitWordParamConeJetPacketProduct

/-! # Inserting a physical multiplier controlled only on the packet support -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


variable {U : Set Plane} {L : ℝ} {f : Plane → ℂ}

lemma SymbolAt.value (hf : SymbolAt f d L U) {x : Plane} (hx : x ∈ U) : ‖f x‖ ≤ L := by
  simpa only [norm_iteratedFDeriv_zero] using (hf x hx).2 0 (Nat.zero_le _)

theorem PacketJets.symbol_mul (ha : PacketJets a m h d k M)
    (x : Plane) (hh : h ∈ Ioc (0:ℝ) 1) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hf : SymbolAt f d L U) (hx : ∀ u ∈ tsupport a, x+√h • u ∈ U) :
    PacketJets (fun u => f (x+√h • u)*a u) m h d k (2^d*L*M) := by
  classical
  let F := fun u => f (x+√h • u)
  have hs (u) (hu : u ∈ tsupport a) : ContDiffAt ℝ ∞ F u :=
    (hf _ (hx u hu)).1.comp u (show ContDiffAt ℝ ∞ (fun v => x+√h • v) u by fun_prop)
  have hb (j) (hj : j ≤ d) (u) (hu : u ∈ tsupport a) :
      ‖iteratedFDeriv ℝ j F u‖ ≤ L := by
    unfold F
    rw [Annulus.norm_rescale (Real.sqrt_pos.mpr hh.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (sqrt_nonneg h)
      (Real.sqrt_le_one.mpr hh.2))).trans ((hf _ (hx _ hu)).2 j hj)
  have hc : ContinuousOn F (tsupport a) := fun u hu => (hs u hu).continuousAt.continuousWithinAt
  have hF : Measurable ((tsupport a).indicator F) :=
    hc.measurable_piecewise continuousOn_const (isClosed_tsupport _).measurableSet
  let G := fun u => F u * a u
  have h₀ (x : Plane) (hh : x ∉ tsupport a) : G =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hh] with v hy
    simp [G,hy]
  refine ⟨?_,fun u => ?_,fun u hu => ?_,fun j hj u hu => ?_⟩
  · refine (hF.aestronglyMeasurable.mul ha.measurable).congr (Eventually.of_forall fun u => ?_)
    change (tsupport a).indicator F u * a u = F u * a u
    by_cases hu : u ∈ tsupport a
    · rw [indicator_of_mem hu]
    rw [image_eq_zero_of_notMem_tsupport hu,mul_zero,mul_zero]
  · by_cases hu : u ∈ tsupport a
    · rw [norm_mul,mul_left_comm]
      exact mul_le_mul ((hf.value (hx u hu)).trans
        (le_mul_of_one_le_left hl (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))
        (ha.tail u) (by positivity) (by positivity)
    rw [image_eq_zero_of_notMem_tsupport hu,mul_zero,norm_zero,mul_zero]
    positivity
  · by_cases hu' : u ∈ tsupport a
    · exact (hs _ hu').mul (ha.smooth _ hu)
    exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq (h₀ _ hu')
  by_cases hu' : u ∈ tsupport a
  case neg =>
    change ‖iteratedFDeriv ℝ j G u‖ ≤ _
    rw [((h₀ _ hu').iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,ContinuousMultilinearMap.opNorm_zero]
    positivity
  refine (Cone.Slab.Jet.leibniz (hs _ hu') (ha.smooth u hu) j).trans ?_
  have he : (∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hj) hl) hm)
  rw [←he,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hb i
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj) u hu') (by positivity))
    (ha.bound _ ((Nat.sub_le _ _).trans hj) u hu) (norm_nonneg _) (by positivity)

end Polygon.Transfer.NormalForm.Sectors.Coherent
