import Polygon.OrbitSpatialErasure
import Polygon.OrbitSpatialIsolated

/-! # Removing the near-vertex cutoffs by inclusion and exclusion -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


namespace CornerCutoff
variable {r : ℝ} (b : CornerCutoff N r) {f : CycleSpace n → ℂ}

def masked (E : Finset (Fin (n+1))) (f : CycleSpace n → ℂ) (z : CycleSpace n) :=
  (b.exterior E z.1 : ℂ) * f z

lemma masked_integrable (E : Finset (Fin (n+1))) (hf : Integrable f) :
    Integrable (b.masked E f) := by
  have h : Continuous (fun z : CycleSpace n => (b.exterior E z.1 : ℂ)) :=
    Complex.continuous_ofReal.comp ((b.exterior_continuous E).comp continuous_fst)
  apply hf.bdd_mul (c:=1) h.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Complex.norm_real,Real.norm_of_nonneg (b.exterior_range E z.1).1]
    exact (b.exterior_range E z.1).2

lemma masked_identity (S : Finset (Fin (n+1))) (f : CycleSpace n → ℂ) (z : CycleSpace n) :
    b.piece S f z =
      ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * b.masked E f z := by
  unfold piece masked
  rw [b.expand_weight,Complex.ofReal_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem erase (S : Finset (Fin (n+1))) (hf : Integrable f) :
    (∫ z, b.piece S f z) =
      ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * ∫ z, b.masked E f z := by
  simp_rw [b.masked_identity S f]
  rw [integral_finsetSum S.powerset (fun E _ => (b.masked_integrable E hf).const_mul _)]
  exact Finset.sum_congr rfl fun E _ => integral_const_mul _ _

lemma erased_isolated {S E : Finset (Fin (n+1))} (hs : S ∈ isolatedSets n)
    (he : E ∈ S.powerset) : Isolated E := by
  classical
  have hh := (Finset.mem_filter.mp hs).2
  have hn := Finset.mem_powerset.mp he
  exact fun i hi hp => hh i (hn hi) (hn hp)

theorem masked_support {E : Finset (Fin (n+1))} {z : CycleSpace n}
    (he : b.masked E f z ≠ 0) (i : Fin (n+1)) (hi : i ∉ E) :
    InteriorCut N (r/2) (z.1 i) := by
  apply b.exterior_support _ i hi
  intro hh
  exact he (by rw [masked,hh,Complex.ofReal_zero,zero_mul])

end CornerCutoff
end Polygon.Transfer.NormalForm.Sectors
