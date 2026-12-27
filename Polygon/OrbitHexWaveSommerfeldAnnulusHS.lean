import Polygon.OrbitHexWaveSommerfeldKernelChain
import Polygon.OrbitHexWaveSommerfeldSquare
import Polygon.OrbitHexWaveSchur

/-! Hilbert--Schmidt estimates for a physical kernel in any Hilbert basis. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate

variable {k : SpatialKernel} {A : Operators Ambient} {B : ℝ}

theorem Acts.square_of_rows (ha : Acts k A) (hk : Controlled k)
    {U : Plane → ℝ} (hU : Integrable U) (hu : ∫ x, U x ≤ B)
    (h : ∀ x, (∫ y, ‖k x y‖^2) ≤ U x) : Square A B := by
  intro ι b
  haveI : Countable ι := Controlled.countable b
  have hi (i : ι) : Integrable (fun x => ‖A (b i) x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hf (s : Finset ι) : ∑ i ∈ s, ‖A (b i)‖^2 ≤ B := by
    simp_rw [←Strict.square_integral (A (b _))]
    rw [←integral_finsetSum _ (fun i _ => hi i)]
    refine (integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) hU ?_).trans hu
    filter_upwards [ae_all_iff.mpr (fun i => ha (b i))] with x hx
    have he : ‖hk.mirror.column x‖^2 = ∫ y, ‖k x y‖^2 := by
      rw [←Strict.square_integral]
      apply integral_congr_ae
      filter_upwards [hk.mirror.column_ae x] with y hy
      simp [hy,mirror]
    simp_rw [hx,←hk.column_inner,norm_inner_symm (hk.mirror.column x)]
    exact (b.orthonormal.sum_inner_products_le _).trans (he.le.trans (h x))
  exact ⟨summable_of_sum_le (fun i => sq_nonneg _) hf,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hf⟩

theorem Acts.schur (ha : Acts k A) (h : Strict.Rows volume k B) (hb : 0 < B) :
    ‖A‖ ≤ B := by
  have hc : Strict.Realized (LinearIsometry.id : Ambient →ₗᵢ[ℂ] Ambient) (LinearIsometry.id : Ambient →ₗᵢ[ℂ] Ambient) A k :=
    ha
  exact hc.norm h hb

end Polygon.Hexagon.Packet.Spectral.Window

