import Polygon.OrbitUnfoldVector

/-! # The measured leading term with a finite vector of real masses -/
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


namespace Record
variable (U : Record G δ) (ha : ClassifiedArms G δ)

def localWeights (E : Finset (Fin (Q.n+1))) (w : G.Y.SlotWord (G.clock E)) : Channel k :=
  if hw : w ∈ kept G E then
    if hp : (U.spot E w hw).Fixed r then
      ∑ u ∈ (U.spot E w hw).sheet, vector ha (U.side E w hw) hp u
    else 0
  else 0

def weights : Channel k :=
  ∑ T ∈ isolatedSets Q.n, ∑ E ∈ T.powerset, ((-1:ℝ)^(T \ E).card) •
    ∑ w ∈ kept G E, U.localWeights ha E w

lemma local_evaluation (hd : Resolves ℓ δ) (E) (w : G.Y.SlotWord (G.clock E))
    (hw : w ∈ kept G E) (x : space n) (s : ℝ) :
    evaluate (tone B G.C (s • x)) (U.localWeights ha E w) = U.answers E w x s := by
  rw [localWeights,answers,dif_pos hw,dif_pos hw,value]
  rcases U.split E w hw with hv|hp
  · rw [dif_neg (fun h => h.1 hv),if_pos hv,map_zero]
  rw [dif_pos hp,if_neg hp.1,map_sum]
  exact Finset.sum_congr rfl fun _ h => evaluate_vector ha hd hp
    (Finset.mem_filter.mp hw).1 (U.check E w hw) h x s

theorem evaluation (hd : Resolves ℓ δ) (x : space n) (s : ℝ) :
    evaluate (tone B G.C (s • x)) (U.weights ha) = U.coefficient x s := by
  unfold weights coefficient signed
  simp only [map_sum,map_smul,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun E _ => ?_
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun w hw => U.local_evaluation ha hd E w hw x s)

theorem measured (hd : Resolves ℓ δ) (x : space n) :
    Rate ((r:ℝ)/2-3/4) (fun h s => B.unscaled G.C hn hR h (s • x) -
      h^((r:ℝ)/2-1) • evaluate (tone B G.C (s • x)) (U.weights ha)) := by
  simp_rw [U.evaluation ha hd]
  exact U.observed hd x

end Record


end Polygon.Transfer.NormalForm.Sectors.Unfold
