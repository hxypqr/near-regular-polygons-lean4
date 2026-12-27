import Polygon.OrbitStageSupported
import Polygon.OrbitStageRecord
import Polygon.OrbitUnfoldSimultaneous
import Polygon.OrbitEscapeRapid

/-! # A common tolerance, including words removed by slot decay -/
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

variable {e₀ : Fin (S.degree+1) → Fin n}

def supported_domains (P : Subdivision hn hR L₀) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin n) (X : Fin (S.degree+1) → Plane)
    (l : Fin (S.degree+1) → Beam.Image) (d : ℝ) :=
  let J := directSet e (elapsed P S) X
  ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S)
    (hw : e = Y.A.edge ∘ w),
    (∀ i, Y.A.supports (w i) ⊆ closedBall (X i) d) →
    ∀ m : Fin (S.degree+1) → Option (Fin n),
      (∀ j i, m j = some i → X j ∈ edge 0 i) →
      (∀ i, diskChart 0 R (X i) (4*d) (m i)) →
    ∀ V : Y.SeriesBundle Z S w J, (∀ i hi, (V i hi).OpenTable) →
    ∀ {C D : Cutoff}, Away C → Away D → Mesh.InBand C D d →
      if I : Mesh.Seed P S e X l then I.Certified F hw.symm m (weight m) V C D
      else ∀ (x : space n) (k : ℕ) (q : ℝ), Rate q (mass F S w X J m V l C D x k)

def supported_tests (P : Subdivision hn hR L₀) : Stage.Test P :=
  fun S e X d => ∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X,
    (CornerPlan.plan _ _ _ hl).Located R →
    (CornerPlan.plan _ _ _ hl).cuts.Nonempty →
    (∀ i, i ∉ directSet e (elapsed P S) X →
      X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts) → supported_domains P S e X l d


lemma supported_seed (I : Mesh.Seed P S e₀ X l) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), supported_domains P S e₀ X l d := by
  filter_upwards [I.uniform,self_mem_nhdsWithin] with d hu (hd : 0 < d)
    Y Z F w hw hs m hm ht V ho C D hc hd' hb
  rw [dif_pos I]
  exact I.certify F hw.symm m _ V C D hd (by linarith : 2*d < 4*d)
    hs hm ht (hu _ _ hw.symm 0) ho hc hd' hb

theorem supported_small (P : Subdivision hn hR L₀) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin n) (X : Fin (S.degree+1) → Plane) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), supported_tests P S e X d := by
  let L := sheets e (elapsed P S) X
  suffices hh : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ a : L, (CornerPlan.plan _ _ _ a.property).Located R →
      (CornerPlan.plan _ _ _ a.property).cuts.Nonempty →
      (∀ i, i ∉ directSet e (elapsed P S) X →
        X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts) → supported_domains P S e X a.val d by
    filter_upwards [hh] with d hd l hl using hd ⟨l,hl⟩
  refine eventually_all.mpr ?_
  rintro ⟨l,hl⟩
  let G := CornerPlan.plan e (elapsed P S) X hl
  by_cases hp : G.Located R ∧ G.cuts.Nonempty ∧ ∀ i, i ∉ directSet e (elapsed P S) X →
      X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts
  · by_cases I : Mesh.Seed P S e X l
    · filter_upwards [supported_seed I] with d hd _ _ _ using hd
    have hm : ∃ i, G.entering i ≠ G.leaving i := by
      by_contra! ha
      exact I ⟨hl,hp.1,ha,hp.2.1,fun i hi => hp.2.2 i (Finset.mem_compl.mp hi)⟩
    filter_upwards [supported_rapid hl hp.1 hp.2.2 hm] with d h _ _ _ Y Z F w he hs m ht hd V ho C D hc hd' hb
    rw [dif_neg I]
    exact h F w he hs m ht hd V ho hc hd' hb
  exact Eventually.of_forall fun _ a b c => (hp ⟨a,b,c⟩).elim


def Extended (ℓ : ℝ) (ρ : Accuracy P) : Prop :=
  Resolves ℓ ρ ∧ ∀ S e X, Reference P ℓ S e X →
    ∀ d ∈ Ioc 0 (ρ S e X), supported_tests P S e X d

theorem choose_extended (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ht : P.t+P.t < 1/2) :
    ∃ ρ : Accuracy P, (∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) ∧ Extended ℓ ρ ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), η ≤ P.radius ∧ ∀ {Y : Mesh P} {Z : Slab},
        4*Y.ε ≤ ℓ → Y.ShortPair Z η → Ready Y Z ℓ η ρ ∧ Prescribed Y Z ℓ η ρ := by
  let T : Stage.Test P := fun S e X d => uniform P ℓ S e X d ∧ supported_tests P S e X d
  have hT : ∀ S e X, Reference P ℓ S e X → ∀ᶠ d in 𝓝[>] (0:ℝ), T S e X d := by
    intro S e X hx
    exact ((Mobile.varying_rate h₅ ht hℓ hx).and
      ((disks_small h₅ hℓ hx).and (tests_small P S e X))).and (supported_small P S e X)
  obtain ⟨ρ,hρ,hh,hr⟩ := Stage.select h₅ hℓ T hT
  refine ⟨ρ,hρ,⟨fun _ _ _ hx _ hd => (hh _ _ _ hx _ hd).1,
    fun _ _ _ hx _ hd => (hh _ _ _ hx _ hd).2⟩,?_⟩
  filter_upwards [hr,prescribed h₅ hℓ ρ hρ,
    (eventually_le_nhds (P.pos.trans P.short)).filter_mono nhdsWithin_le_nhds]
    with η hu hv hη
  exact ⟨hη,fun hε hs => ⟨hu hε hs,hv hs⟩⟩

lemma Extended.atlas (h : Extended ℓ ρ) (hf : A.Fixed r) (hr : 0 < r) (hl : l ∈ A.sheet) :
    supported_domains P S (Y.A.edge ∘ w) A.center l A.d := by
  apply A.test (T:=supported_tests P) h.2 l hl (A.located _)
  · exact Finset.card_pos.mp (show 0 < A.freeᶜ.card by rw [hf.2.2.1]; exact hr)
  exact hf.2.2.2

end Polygon.Transfer.NormalForm.Sectors.Unfold
