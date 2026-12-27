import Polygon.OrbitStageComplete

/-! # The all-word channel sum has the same evaluation as the trimmed trace -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff



namespace Complete
variable (U : Complete G δ) (ha : ClassifiedArms G δ)

def localWeights (E) (w : G.Y.SlotWord (G.clock E)) : Channel k :=
  if hw : included G E w then
    if hp : (U.spot E w hw).Fixed r then
      ∑ u ∈ (U.spot E w hw).sheet, vector ha (U.side E w hw) hp u
    else 0
  else 0

def weights : Channel k :=
  ∑ T ∈ isolatedSets Q.n, ∑ E ∈ T.powerset, ((-1:ℝ)^(T \ E).card) •
    ∑ w : G.Y.SlotWord (G.clock E), U.localWeights ha E w

theorem value_eq (hd : Extended ℓ δ) (E) (w : G.Y.SlotWord (G.clock E))
    (hw : included G E w) (x : space n) (s : ℝ) :
    evaluate (tone B G.C (s • x)) (U.localWeights ha E w) =
      value (U.spot E w hw) G.F (U.side E w hw) (adjusted B G.hc) G.D x s := by
  rw [localWeights,dif_pos hw,value]
  rcases U.split E w hw with hv|hp
  · rw [dif_neg (fun h => h.1 hv),if_pos hv,map_zero]
  rw [dif_pos hp,if_neg hp.1,map_sum]
  exact Finset.sum_congr rfl fun _ h => evaluate_supported ha hd hp (U.check E w hw) h x s

theorem member_zero {E} {w : G.Y.SlotWord (G.clock E)}
    (hd : Extended ℓ δ) (hw : w ∉ kept G E) (x : space n) (s : ℝ) (hs : s ∈ Icc 0 1) :
    evaluate (tone B G.C (s • x)) (U.localWeights ha E w) = 0 := by
  by_cases hi : included G E w
  · obtain ⟨hm,hc⟩ := hi.missed hw
    rw [U.value_eq ha hd E w hi]
    exact missed_value G.F (NeZero.pos r) hd G.confined (adjusted_away B G.hc) G.hd
      (Stage.tuned_band G (U.spot E w hi)) (U.check E w hi) (U.fixed E w hi hc) hm x s hs
  rw [localWeights,dif_neg hi,map_zero]

theorem evaluation (hd : Extended ℓ δ) (x : space n) (s : ℝ) (hs : s ∈ Icc 0 1) :
    evaluate (tone B G.C (s • x)) (U.weights ha) = U.record.coefficient x s := by
  unfold weights Record.coefficient signed
  simp only [map_sum,map_smul,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun E _ => ?_
  apply congrArg (_ * ·)
  refine (Finset.sum_subset (Finset.subset_univ (kept G E))
    (fun w _ hw => U.member_zero ha hd hw x s hs)).symm.trans ?_
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Record.answers,dif_pos hw]
  exact U.value_eq ha hd E w (.inl hw) x s

theorem approximation (hd : Extended ℓ δ)
    (h : ∀ x, ∀ s ∈ Icc (0:ℝ) 1, evaluate (tone B G.C (s • x)) (U.weights ha) =
      B.frozen G.C (s • x)) : B.Approximation G.C hn hR := by
  apply U.record.approximation hd.1
  intro x s hs
  exact (U.evaluation ha hd x s hs).symm.trans (h x s hs)

end Complete
end Polygon.Transfer.NormalForm.Sectors.Unfold
