import Polygon.OrbitEscapeFirst

/-! # Rapid decay for unresolved directions of full-plane phases -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Metric
open scoped Classical ContDiff

namespace FastPatch

private lemma normalize {h : ℝ} (hh : 0 < h) (k d : ℕ) :
    (√h:ℂ)⁻¹^d * ((↑(2*π*h):ℂ)^(k+1))⁻¹ =
      ((↑(2*π):ℂ)^(k+1))⁻¹ * (↑(h ^ (-((1/2:ℝ)*(d:ℝ)+↑(k+1:ℕ)))):ℂ) := by
  rw [Real.sqrt_eq_rpow,Real.rpow_neg hh.le,Real.rpow_add hh,
    Real.rpow_mul_natCast hh.le,Real.rpow_natCast]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,mul_inv_rev,inv_pow]
  ring

theorem physical_rapid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {K : Set E} {φ : ℝ × ℝ → E → ℝ} {a : ℝ × ℝ → E → ℂ}
    {D : E} {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact K)
    (hφ : regular (slab δ) K φ D) (ha : symbol (slab δ) K a)
    (k d : ℕ) (q : ℝ) :
    Rate q (fun h s => physicalMass k d (φ (h,s)) (a (h,s)) h) := by
  let B : Patch E := ⟨φ,a,D,((1/2:ℝ)*(d:ℝ)+↑(k+1:ℕ)),δ,hδ,K,hK,ha,hφ⟩
  obtain ⟨A,hA⟩ := B.rapid q
  refine ⟨‖((↑(2*π):ℂ)^(k+1))⁻¹‖ * A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h hu (hh : 0 < h) s hs
  have he : physicalMass k d (φ (h,s)) (a (h,s)) h =
      ((↑(2*π):ℂ)^(k+1))⁻¹ * ∫ v, B.field h s v := by
    unfold physicalMass Patch.field
    rw [integral_smul,Complex.real_smul,← mul_assoc,normalize hh,mul_assoc]
    rfl
  rw [he,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu s hs) (norm_nonneg _)

end FastPatch

end Polygon.Transfer.NormalForm.Sectors
