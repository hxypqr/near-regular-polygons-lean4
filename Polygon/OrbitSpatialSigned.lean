import Polygon.OrbitSpatialScheduled
import Polygon.OrbitSpatialRaw

/-! # Summing uniform trace errors along a moving family of domains -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}


theorem traced_rate {F G : OperatorFamily} (he : ∀ σ, 0 < σ → TraceError σ F G)
    (hn : 3 ≤ N) (hR : Regular N R) (x : space N)
    (b : HilbertBasis ι ℂ Ambient) (q : ℝ) :
    Rate q (fun h s => spatialTrace b (F (domain hn hR x h s) h) -
      spatialTrace b (G (domain hn hR x h s) h)) := by
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨M,hM⟩ := (he σ hσ).scalar j
  apply Rate.lower _ hj.le
  refine ⟨M,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h hs hh hu s hs'
  rw [Real.rpow_natCast]
  exact hM _ (hs s hs') h hh hu.le b

lemma constant_rate {q : ℝ} {f : ℝ → ℝ → ℂ} (hf : Rate q f) (c : ℂ) :
    Rate q (fun h s => c * f h s) := by
  obtain ⟨M,hM⟩ := hf
  refine ⟨‖c‖*M,?_⟩
  filter_upwards [hM] with h hm s hs
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm s hs) (norm_nonneg _)

theorem signed_rate {q : ℝ} (f g : Finset (Fin (n+1)) → ℝ → ℝ → ℂ)
    (he : ∀ E, Rate q (fun h s => f E h s - g E h s)) :
    Rate q (fun h s =>
      (∑ S ∈ isolatedSets n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * f E h s) -
      ∑ S ∈ isolatedSets n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * g E h s) := by
  simp_rw [← Finset.sum_sub_distrib,← mul_sub]
  exact Rate.sum _ _ fun S _ => Rate.sum _ _ fun E _ => constant_rate (he E) _

end Polygon.Transfer.NormalForm.Sectors
