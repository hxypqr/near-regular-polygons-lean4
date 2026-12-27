import Polygon.OrbitWordParamConeJetPacketJets

/-! # Finite Schwartz seminorm control of a terminal packet -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


open SchwartzMap Seminorm

def packetSeminorm (d k : ℕ) (f : 𝓢(Plane,ℂ)) :=
  2^(k+4)*(SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ (k+4) 0 f) +
    ∑ j ∈ Finset.range (d+1), SchwartzMap.seminorm ℝ 0 j f

lemma packetSeminorm_nonneg (d k : ℕ) (f : 𝓢(Plane,ℂ)) : 0 ≤ packetSeminorm d k f :=
  add_nonneg (mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
    (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)

theorem PacketJets.schwartz (f : 𝓢(Plane,ℂ)) (m : ℕ) (h : ℝ) (d k : ℕ) :
    PacketJets f m h d k (packetSeminorm d k f) := by
  refine ⟨f.continuous.aestronglyMeasurable,?_,fun _ _ => f.smooth'.contDiffAt,?_⟩
  · intro u
    refine le_trans ?_ (le_add_of_nonneg_right
      (Finset.sum_nonneg (s:=Finset.range (d+1)) fun j _ => apply_nonneg (SchwartzMap.seminorm ℝ 0 j) f))
    rcases le_total ‖u‖ 1 with hu|hu
    · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
        ((f.norm_le_seminorm ℝ u).trans (le_add_of_nonneg_right (apply_nonneg _ _)))
        (norm_nonneg _) (by positivity)
    calc
      _ ≤ (2*‖u‖)^(k+4) * ‖f u‖ := by gcongr; linarith
      _ = 2^(k+4) * (‖u‖^(k+4) * ‖f u‖) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((f.norm_pow_mul_le_seminorm ℝ (k+4) u).trans
        (le_add_of_nonneg_left (apply_nonneg _ _))) (by positivity)
  intro j hj u _
  unfold packetSeminorm
  exact (f.norm_iteratedFDeriv_le_seminorm ℝ j u).trans ((Finset.single_le_sum
    (f:=fun j => SchwartzMap.seminorm ℝ 0 j f) (fun j _ => apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))))

end Polygon.Transfer.NormalForm.Sectors.Coherent
