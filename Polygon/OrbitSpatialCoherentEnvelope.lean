import Polygon.OrbitSpatialSupportMask
import Polygon.OrbitWordParamSobolev

/-! # Finite-derivative Fourier decay of the rescaled packet envelope -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open scoped ContDiff
open Tail
variable {a : Plane → ℂ} {d : ℕ} {M : ℝ}

def Envelope (a : Plane → ℂ) (d : ℕ) (M : ℝ) :=
  ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
    ∀ j ≤ d, (∫ y, ‖iteratedFDeriv ℝ j a y‖) ≤ M

def jetLoss (d : ℕ) := (2:ℝ)^d * (d+1:ℕ)

theorem Envelope.decay (ha : Envelope a d M) (η : Plane) :
    ‖η‖^d * ‖𝓕 a η‖ ≤ jetLoss d * M := by
  let f := ha.2.1.toSchwartzMap ha.1
  have he := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f.smooth ⊤)
    (fun k j _ _ => f.integrable_pow_mul_iteratedFDeriv volume k j)
    (k:=0) (n:=d) (K:=⊤) le_top le_top η
  have hb : ‖η‖^d * ‖𝓕 a η‖ ≤
      2^d * ∑ j ∈ Finset.range (d+1), ∫ y, ‖iteratedFDeriv ℝ j a y‖ := by
    simpa only [pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add,Finset.sum_product,
      Finset.range_one,Finset.sum_singleton,norm_iteratedFDeriv_zero] using! he
  rw [jetLoss,mul_assoc]
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.range (d+1))
      (fun j hj => ha.2.2 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

end Polygon.Transfer.NormalForm.Sectors.Coherent
