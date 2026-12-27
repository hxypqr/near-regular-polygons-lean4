import Polygon.OrbitMobileMassCore

/-! # Continuous moving weights on a registered trajectory

Integrating the partition gives the exact period of a clear trajectory
in every dimension. No regularity of the polygon boundary or of the
sampled curve beyond continuity is needed in the integration step. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L r : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {z : space n} {S : Window.Schedule (P.n+1)} {E : Finset (Fin (P.n+1))}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

namespace Mobile
variable (B : Mobile Y Z)
    (H : ∀ E, Isolated E → Synced E (F E))

def registered (r : ℝ) (z : space n) (E : Finset (Fin (P.n+1)))
    (w : Y.SlotWord (F E)) (X : Fin (P.n+1) → Plane) :=
  if h : Isolated E then B.gateProduct r z (fun i => X ((H E h).sites i).val) w else 0

theorem registered_continuous (r : ℝ) (z : space n) (w : Y.SlotWord (F E)) :
    Continuous (B.registered H r z E w) := by
  change Continuous (fun X => B.registered H r z E w X)
  by_cases h : Isolated E
  · simp only [registered,dif_pos h]
    exact (B.gateProduct_smooth r w).continuous.comp
      (continuous_const.prodMk (continuous_pi fun i => continuous_apply ((H E h).sites i).val))
  simp only [registered,dif_neg h]
  exact continuous_const

theorem registered_sum (r : ℝ) (z : space n) (h : Isolated E) (X : Fin (P.n+1) → Plane) :
    ∑ w : Y.SlotWord (F E), B.registered H r z E w X =
      ∏ i ∈ Finset.univ \ E, B.far r z (X i) := by
  simp only [registered,dif_pos h]
  exact B.word_sum r z (H E h) X

theorem registered_signed (hz : B.Ready z) {X : Fin (P.n+1) → Plane}
    (hx : ∀ i, X i ∈ R.pts) (hc : Clear n r X) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∑ w : Y.SlotWord (F E), B.registered H r z E w X = 1 := by
  refine Eq.trans ?_ (B.signed_partition hz hx hc)
  exact Finset.sum_congr rfl fun _ hs => Finset.sum_congr rfl fun _ he =>
    congrArg (_ * ·) (B.registered_sum H r z (CornerCutoff.erased_isolated hs he) X)

theorem signed_integral (hz : B.Ready z) {X : ℝ → Fin (P.n+1) → Plane}
    (hL : 0 ≤ L) (hX : ContinuousOn X (Icc 0 L))
    (hx : ∀ᵐ t ∂volume.restrict (Icc 0 L), (∀ i, X t i ∈ R.pts) ∧ Clear n r (X t)) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∑ w : Y.SlotWord (F E), ∫ t in Icc 0 L, B.registered H r z E w (X t) = L := by
  let g E t := ∑ w : Y.SlotWord (F E), B.registered H r z E w (X t)
  let f (S : Finset (Fin (P.n+1))) t := ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card * g E t
  have hu (E) (w : Y.SlotWord (F E)) : IntegrableOn
      (fun t => B.registered H r z E w (X t)) (Icc 0 L) :=
    ((B.registered_continuous H r z w).comp_continuousOn hX).integrableOn_Icc
  have hg (E) : IntegrableOn (g E) (Icc 0 L) :=
    integrable_finsetSum _ (fun w _ => hu E w)
  have hf (S) : IntegrableOn (f S) (Icc 0 L) :=
    integrable_finsetSum _ (fun E _ => (hg E).const_mul _)
  have he (S : Finset (Fin (P.n+1))) :
      ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
        ∑ w : Y.SlotWord (F E), ∫ t in Icc 0 L, B.registered H r z E w (X t) =
      ∫ t in Icc 0 L, f S t := by
    unfold f
    rw [integral_finsetSum _ (fun E _ => (hg E).const_mul _)]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [integral_const_mul,← integral_finsetSum _ (fun w _ => hu E w)]
  rw [Finset.sum_congr rfl (fun S _ => he S),← integral_finsetSum _ (fun S _ => hf S)]
  have ht : ∫ t in Icc (0:ℝ) L, (1:ℝ) = L := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hL,sub_zero,smul_eq_mul,mul_one]
  exact (integral_congr_ae (hx.mono fun t ht => B.registered_signed H hz ht.1 ht.2)).trans ht

end Mobile
end Polygon.Transfer.NormalForm.Sectors
