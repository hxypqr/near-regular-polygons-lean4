import Polygon.OrbitSpatialSelect
import Polygon.OrbitSpatialPartition

/-! # Expansion by isolated vertex sets inside the exact retarded integrals -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


namespace CornerCutoff
variable {r : ℝ} (b : CornerCutoff N r) {f : CycleSpace n → ℂ}

def piece (S : Finset (Fin (n+1))) (f : CycleSpace n → ℂ) (z : CycleSpace n) :=
  (b.weight S z.1 : ℂ) * f z

lemma piece_integrable (S : Finset (Fin (n+1))) (hf : Integrable f) :
    Integrable (b.piece S f) := by
  have h : Continuous (fun z : CycleSpace n => (b.weight S z.1 : ℂ)) :=
    Complex.continuous_ofReal.comp ((b.weight_continuous S).comp continuous_fst)
  apply hf.bdd_mul (c:=1) h.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Complex.norm_real, Real.norm_of_nonneg (b.weight_range S z.1).1]
    exact (b.weight_range S z.1).2

theorem expand (hf : Integrable f) (he : Function.support f ⊆ {z | Clear N r z.1}) :
    (∫ z, f z) = ∑ S ∈ isolatedSets n, ∫ z, b.piece S f z := by
  rw [← integral_finsetSum _ (fun S _ => b.piece_integrable S hf)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change f z = ∑ S ∈ isolatedSets n, (b.weight S z.1 : ℂ) * f z
  rw [← Finset.sum_mul,← Complex.ofReal_sum]
  by_cases hz : f z = 0
  · rw [hz,mul_zero]
  rw [b.isolated_partition (he (a:=z) hz),Complex.ofReal_one,one_mul]

end CornerCutoff

namespace Mesh
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P) {k d : ℕ} {r : ℝ}

def isolated (b : CornerCutoff N r) (C D : Cutoff) (x : space N)
    (c : Y.Classify k d) (j : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∫ z, b.piece S (Y.grouped C D x c j h s) z

theorem localized_isolated (H : Y.ClearMesh r) (b : CornerCutoff N r)
    (C D : Cutoff) (x : space N) (c : Y.Classify k d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ j,
      Y.localized C D x c j h s = Y.isolated b C D x c j h s := by
  filter_upwards [Y.localized_joint C D x c] with h he s hs j
  exact (he s hs j).2.trans (b.expand (he s hs j).1 (Y.clear_support H C D x c j h s))

end Mesh
end Polygon.Transfer.NormalForm.Sectors
