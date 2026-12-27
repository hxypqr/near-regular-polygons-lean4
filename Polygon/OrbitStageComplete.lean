import Polygon.OrbitStageMiss
import Polygon.OrbitStageCount
import Polygon.OrbitUnfoldVector
import Polygon.OrbitUnfoldObserved

/-! # Keeping every geometric word needed for the density sum

The measured trace retains its original exclusions. Only the coefficient
bookkeeping uses the larger pool. On an analytically discarded word its
full contribution is exactly zero by comparison of the two rates. -/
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



def included (G : Tuned B Q ℓ η) (E) (w : G.Y.SlotWord (G.clock E)) :=
  w ∈ kept G E ∨ ((∀ i, ¬G.Y.nearTip ℓ (w i)) ∧
    ¬G.Y.Overfull G.Z (G.clock E) w r ∧ HasCode G.Y ℓ (G.clock E) w)

structure Complete (G : Tuned B Q ℓ η) (δ : Accuracy Q) where
  spot : ∀ E w, included G E w → Spot G.Y G.Z ℓ η δ (G.clock E) w
  side : ∀ E w, included G E w → Fin ((G.clock E).degree+1) → Option (Fin n)
  check : ∀ E w hw, Sheet (spot E w hw) (side E w hw)
  split : ∀ E w hw, (spot E w hw).Varying ∨ (spot E w hw).Fixed r
  fixed : ∀ E w hw, HasCode G.Y ℓ (G.clock E) w → (spot E w hw).Fixed r

def Complete.record (U : Complete G δ) : Record G δ where
  spot E w hw := U.spot E w (.inl hw)
  side E w hw := U.side E w (.inl hw)
  check E w hw := U.check E w (.inl hw)
  split E w hw := U.split E w (.inl hw)

theorem Complete.honest (U : Complete G δ) : U.record.Honest :=
  fun E w hw => U.fixed E w (.inl hw)

lemma included.not_overfull {E} {w : G.Y.SlotWord (G.clock E)} (hw : included G E w) :
    ¬G.Y.Overfull G.Z (G.clock E) w r :=
  hw.elim (fun h => (Finset.mem_filter.mp h).2) (fun h => h.2.1)

lemma included.missed {E} {w : G.Y.SlotWord (G.clock E)} (hw : included G E w)
    (hn : w ∉ kept G E) :
    G.Y.slotMiss G.Z (G.clock E) w ∧ HasCode G.Y ℓ (G.clock E) w := by
  obtain ⟨ho,he,hc⟩ := hw.resolve_left hn
  refine ⟨?_,hc⟩
  by_contra h
  exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,h⟩,he⟩)

theorem complete (hd : Extended ℓ δ) (hr : Ready G.Y G.Z ℓ η δ)
    (hp : Prescribed G.Y G.Z ℓ η δ) (ht : Classifies G δ) :
    Nonempty (Complete G δ) := by
  have hu (E) (w : G.Y.SlotWord (G.clock E)) (hw : included G E w) :
      ∃ A : Spot G.Y G.Z ℓ η δ (G.clock E) w, HasCode G.Y ℓ (G.clock E) w → A.Fixed r := by
    by_cases hc : HasCode G.Y ℓ (G.clock E) w
    · obtain ⟨A,hA⟩ := hp _ _ hc
      exact ⟨A,fun _ => (ht _ _ hw.not_overfull A).resolve_left hA⟩
    have h : w ∈ kept G E := hw.resolve_right (fun h => hc h.2.2)
    exact ⟨Classical.choice (hr _ _ (Finset.mem_filter.mp h).1),fun h => (hc h).elim⟩
  choose p hu using hu
  exact ⟨⟨p,fun E w hw => (sheet_of (p E w hw) hd.1).2.choose,
    fun E w hw => (sheet_of (p E w hw) hd.1).2.choose_spec,
    fun E w hw => ht _ _ hw.not_overfull (p E w hw),hu⟩⟩

variable {S₁ : Window.Schedule (Q.n+1)} {w₁ : G.Y.SlotWord S₁}
    {p : Spot G.Y G.Z ℓ η δ S₁ w₁} {u : Fin (S₁.degree+1) → Beam.Image}
    {m₁ : Fin (S₁.degree+1) → Option (Fin n)}
    (ha : ClassifiedArms G δ)

theorem evaluate_supported (hd : Extended ℓ δ) (hp : p.Fixed r)
    (hm : Sheet p m₁) (hu : u ∈ p.sheet)
    (x : space n) (s : ℝ) :
    evaluate (tone B G.C (s • x)) (vector ha m₁ hp u) =
      entry p G.F m₁ (adjusted B G.hc) G.D u x s := by
  unfold vector entry
  split
  next I =>
    have ht := hm.2.self_of_nhds
    rw [regular_zero hn hR] at ht
    have he := hd.atlas hp (NeZero.pos r) hu G.F w₁ rfl p.support m₁ hm.1 ht
      (openBundle hp.strict) (openBundle_open hp.strict) (adjusted_away B G.hc) G.hd.away
      (Stage.tuned_band G p)
    rw [dif_pos I] at he
    have hi := (ha _ _ p hp u I).choose_spec.choose_spec
    rw [evaluate_single]
    exact (he.profile G.hd G.confined x s _ _ hi.1 hi.2).symm
  simp


end Polygon.Transfer.NormalForm.Sectors.Unfold
