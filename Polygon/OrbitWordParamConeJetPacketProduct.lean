import Polygon.OrbitWordParamConeJetPacketJets
import Polygon.OrbitWordParamConeJetProduct
import Polygon.OrbitSpatialCoherentZoom

/-! # Local multiplication of propagated packets, allowing nonsmooth remote cutoffs -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


variable {f : Plane → ℂ} {L : ℝ}

theorem PacketJets.multiply (ha : PacketJets a m h d k M) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hf : AEStronglyMeasurable f volume)
    (hb : ∀ u, ‖f u‖ ≤ L)
    (hs : ∀ u, ‖u‖ ≤ 2*packetRadius m h → ContDiffAt ℝ ∞ f u ∧
      ∀ j ≤ d, ‖iteratedFDeriv ℝ j f u‖ ≤ L) :
    PacketJets (fun u => f u * a u) m h d k (2^d*L*M) := by
  refine ⟨hf.mul ha.measurable,?_,fun u hu => (hs u hu).1.mul (ha.smooth u hu),?_⟩
  · intro u
    rw [norm_mul,mul_left_comm]
    exact mul_le_mul ((hb u).trans
      (le_mul_of_one_le_left hl (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))
      (ha.tail u) (by positivity) (by positivity)
  intro j hj x hx
  refine (Cone.Slab.Jet.leibniz (hs x hx).1 (ha.smooth x hx) j).trans ?_
  have he : (∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hj) hl) hm)
  rw [←he,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hs x hx).2 i hi') (by positivity))
    (ha.bound _ ((Nat.sub_le _ _).trans hj) x hx) (norm_nonneg _) (by positivity)

theorem PacketJets.zoom_mul (ha : PacketJets a m h d k M)
    (x : Plane) (hh : h ∈ Ioc (0:ℝ) 1) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hf : Measurable f) (hb : ∀ u, ‖f u‖ ≤ L)
    (hs : ∀ u, ‖u‖ ≤ 2*packetRadius m h → ContDiffAt ℝ ∞ f (x+√h • u) ∧
      ∀ j ≤ d, ‖iteratedFDeriv ℝ j f (x+√h • u)‖ ≤ L) :
    PacketJets (fun u => f (x+√h • u)*a u) m h d k (2^d*L*M) := by
  apply ha.multiply (f:=fun u => f (x+√h • u)) hm hl (hf.comp (by fun_prop)).aestronglyMeasurable (fun _ => hb _)
  intro u hu
  refine ⟨(hs u hu).1.comp u (f:=fun v => x+√h • v)
    (show ContDiffAt ℝ ∞ (fun v => x+√h • v) u by fun_prop),fun j hj => ?_⟩
  rw [Annulus.norm_rescale (Real.sqrt_pos.mpr hh.1)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (sqrt_nonneg h)
    (Real.sqrt_le_one.mpr hh.2))).trans ((hs u hu).2 j hj)

end Polygon.Transfer.NormalForm.Sectors.Coherent
