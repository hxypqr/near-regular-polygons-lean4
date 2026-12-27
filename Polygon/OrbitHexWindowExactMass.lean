import Polygon.OrbitHexWindowExactIdentified
import Polygon.OrbitSpatialEraseIntegral

/-! # Basepoint multiplicity in the signed hexagon trace

Summing over the isolated erasures counts every basepoint once.
The proof allows exceptional times in a null set. It also gives a
linear identity for a finite collection of unnormalised orbit densities. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {L r : ℝ} {n : ℕ}

theorem CornerCutoff.signed_mass (b : CornerCutoff 6 r) (hL : 0 < L)
    {X : ℝ → Fin (n+1) → Plane} (hX : ContinuousOn X (Icc 0 L))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 L), Clear 6 r (X t))
    (a : Finset (Fin (n+1)) → ℝ)
    (ha : ∀ E, Isolated E → a E = ∫ t in Icc 0 L, b.exterior E (X t)) :
    ∑ S ∈ isolatedSets n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card * a E = L := by
  have he (S : Finset (Fin (n+1))) (hs : S ∈ isolatedSets n) :
      ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card * a E =
        ∫ t in Icc 0 L, b.weight S (X t) := by
    simp_rw [b.expand_weight]
    rw [integral_finsetSum]
    swap
    · intro E _
      exact (((b.exterior_continuous E).comp_continuousOn hX).integrableOn_Icc).const_mul _
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [ha E (CornerCutoff.erased_isolated hs hE),integral_const_mul]
  rw [Finset.sum_congr rfl he,← integral_finsetSum]
  swap
  · intro S _
    exact ((b.weight_continuous S).comp_continuousOn hX).integrableOn_Icc
  have ht : ∫ t in Icc (0:ℝ) L, (1:ℝ) = L := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,smul_eq_mul,mul_one]
  exact (integral_congr_ae (hc.mono fun t ht => b.isolated_partition ht)).trans ht

theorem signed_densities (a : Finset (Fin (n+1)) → Fin 48 → ℝ)
    (ha : ∀ i, ∑ S ∈ isolatedSets n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card * a E i = L)
    (f : Fin 48 → ℂ) :
    (∑ S ∈ isolatedSets n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
      ∑ i, a E i • f i) = ∑ i, L • f i := by
  have he (i : Fin 48) : L • f i = ∑ S ∈ isolatedSets n, ∑ E ∈ S.powerset,
      (-1:ℂ)^(S \ E).card * (a E i • f i) := by
    rw [←ha i]
    simp only [Finset.sum_smul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_one,mul_assoc]
  rw [Finset.sum_congr rfl (fun i _ => he i),Finset.sum_comm (s:=Finset.univ)]
  exact Finset.sum_congr rfl fun S _ => by rw [Finset.sum_comm (s:=Finset.univ)];simp only [Finset.mul_sum]

end Polygon.Transfer.NormalForm.Sectors

