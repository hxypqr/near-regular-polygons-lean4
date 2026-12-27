import Polygon.OrbitUnfoldTests
import Polygon.OrbitStageClock

/-! # Schedules and a common reference assignment for the measured trace -/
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

def kept (G : Tuned B Q ℓ η) (E : Finset (Fin (Q.n+1))) :=
  Mobile.kept (B:=B) (T:=G.clock) G.Y G.Z r ℓ E

structure Record (G : Tuned B Q ℓ η) (δ : Accuracy Q) where
  spot : ∀ E (w : G.Y.SlotWord (G.clock E)), w ∈ kept G E → Spot G.Y G.Z ℓ η δ (G.clock E) w
  side : ∀ E (w : G.Y.SlotWord (G.clock E)), w ∈ kept G E →
    Fin ((G.clock E).degree+1) → Option (Fin n)
  check : ∀ E w hw, Sheet (spot E w hw) (side E w hw)
  split : ∀ E w hw, (spot E w hw).Varying ∨ (spot E w hw).Fixed r

def Classifies (G : Tuned B Q ℓ η) (δ : Accuracy Q) : Prop :=
  ∀ S (w : G.Y.SlotWord S), ¬G.Y.Overfull G.Z S w r →
    ∀ A : Spot G.Y G.Z ℓ η δ S w, A.Varying ∨ A.Fixed r

lemma record (hd : Resolves ℓ δ) (hr : Ready G.Y G.Z ℓ η δ) (ht : Classifies G δ) :
    Nonempty (Record G δ) := by
  let p := fun E (w : G.Y.SlotWord (G.clock E)) (hw : w ∈ kept G E) =>
    Classical.choice (hr _ _ (Finset.mem_filter.mp hw).1)
  exact ⟨⟨p,fun E w hw => (sheet_of (p E w hw) hd).2.choose,
    fun E w hw => (sheet_of (p E w hw) hd).2.choose_spec,
    fun E w hw => ht _ _ (Finset.mem_filter.mp hw).2 (p E w hw)⟩⟩


abbrev Answers (G : Tuned B Q ℓ η) :=
  ∀ E, G.Y.SlotWord (G.clock E) → space n → ℝ → ℂ

def signed (G : Tuned B Q ℓ η) (a : Answers G) (x : space n) (s : ℝ) : ℂ :=
  ∑ U ∈ isolatedSets Q.n, ∑ E ∈ U.powerset, (-1:ℂ)^(U \ E).card *
    ∑ w ∈ kept G E, a E w x s

theorem collect {a : Answers G} (b : HilbertBasis ι ℂ Ambient) (x : space n)
    (hw : ∀ E, ∀ w ∈ kept G E, Rate ((r:ℝ)/2-3/4) (fun h s =>
      G.F.localTrace (B:=B) (T:=G.clock) b G.hc G.hd x E w h s -
        h^((r:ℝ)/2-1) • a E w x s)) :
    Rate ((r:ℝ)/2-3/4) (fun h s => B.unscaled G.C hn hR h (s • x) -
      h^((r:ℝ)/2-1) • signed G a x s) := by
  have hobs := (G.F.observed_trimmed B G.five G.clear).choose_spec.2 b G.hc G.hd x
  have hu : Rate ((r:ℝ)/2-3/4) (fun h s =>
      G.F.trimmed b ℓ G.clock (adjusted_away B G.hc) G.hd.away x r h s -
        h^((r:ℝ)/2-1) • signed G a x s) := by
    unfold Mobile.trimmed signed kept Mobile.kept
    simp_rw [Finset.smul_sum,← mul_smul_comm,← Finset.sum_sub_distrib,← mul_sub]
    refine Rate.sum _ _ fun S _ => Rate.sum _ _ fun E _ => constant_rate ?_ _
    simp_rw [Finset.smul_sum,← Finset.sum_sub_distrib]
    exact Rate.sum _ _ (hw E)
  simpa only [Tuned.clock,sub_add_sub_cancel] using hobs.add hu


end Polygon.Transfer.NormalForm.Sectors.Unfold
