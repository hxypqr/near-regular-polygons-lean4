import Polygon.OrbitSpatialInitialBound

/-! # Reverse the momentum when testing a positive half-wave against a packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail Tail.Fan OrbitMark CutOrder
open scoped ContDiff

lemma SymbolAt.conjugate {f : Plane → ℂ} {d : ℕ} {L : ℝ} {U : Set Plane}
    (hf : SymbolAt f d L U) : SymbolAt (fun y => conj (f y)) d L U := by
  intro y hy
  obtain ⟨hs,hb⟩ := hf y hy
  refine ⟨Complex.conjCLE.contDiff.contDiffAt.comp _ hs,fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (Complex.conjLIE.toLinearIsometry ∘ f) y‖ ≤ L
  rw [Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
    hs (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)]
  exact hb k hk

lemma phase_flip (a : ℝ) : conj (Hexagon.Packet.phase a) = Hexagon.Packet.phase (-a) := by
  rw [Hexagon.Packet.phase,Hexagon.Packet.phase,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,mul_neg,neg_mul]

namespace Profile
variable (G : Profile)

def reverse : Profile where
  g y := conj (G.g y)
  measurable := Complex.conjCLE.continuous.measurable.comp G.measurable
  bounded := by simpa using G.bounded
  finite := by simpa using G.finite
  mass := by simpa using G.mass

lemma reverse_smooth (hf : ContDiff ℝ ∞ G.g) : ContDiff ℝ ∞ G.reverse.g :=
  Complex.conjCLE.contDiff.comp hf

lemma reverse_support : Function.support G.reverse.g = Function.support G.g := by
  ext x
  simp [reverse,Function.mem_support]

theorem reverse_reject {n : ℕ} [NeZero n] {A : Layout n} {z : space n} {e : Fin n}
    {B a h : ℝ} {D : ℕ → ℝ} {u : FilterMask} (hh : 0 < h)
    (hs : A.Smooth) (H : Shear.Billiard.Angular.Screen z e B a D u)
    (j : Fin A.count) (x ξ : Plane) :
    ∀ᵐ p ∂volume, reject (A.m j) u ((G.reverse.dilate hh).scaled h x (-ξ)) p =
      conj (reject (A.m j) u ((G.dilate hh).scaled h x ξ) p) := by
  filter_upwards [reject_ae (A.m j) u ((G.reverse.dilate hh).scaled h x (-ξ)),
    reject_ae (A.m j) u ((G.dilate hh).scaled h x ξ),
    ((G.dilate hh).wave_mem x ((2*π*h)⁻¹ • ξ)).coeFn_toLp,
    ((G.reverse.dilate hh).wave_mem x ((2*π*h)⁻¹ • (-ξ))).coeFn_toLp] with p hr hg h₁ h₂
  obtain ⟨y,_,hy⟩ := hs.outsideWeight_real H j p
  rw [hr,hg,hy,scaled,scaled,packet,packet,h₁,h₂]
  simp only [wave,dilate,reverse,smul_neg,inner_neg_right,neg_neg,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply]
  rw [Real.fourierChar_apply,Real.fourierChar_apply,←Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,mul_neg,mul_neg]
  simp

end Profile
end Polygon.Transfer.NormalForm.Sectors.Coherent
