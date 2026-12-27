import Polygon.OrbitUnfoldTests

/-! # Simultaneous control of both stationary and escaping sheets -/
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

theorem tests_small (P : Subdivision hn hR L₀) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin n) (X : Fin (S.degree+1) → Plane) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), tests P S e X d := by
  let L := sheets e (elapsed P S) X
  suffices hh : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ a : L, (CornerPlan.plan _ _ _ a.property).Located R →
      (CornerPlan.plan _ _ _ a.property).cuts.Nonempty →
      (∀ i, i ∉ directSet e (elapsed P S) X →
        X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts) → domains P S e X a.val d by
    filter_upwards [hh] with d hd l hl using hd ⟨l,hl⟩
  refine eventually_all.mpr ?_
  rintro ⟨l,hl⟩
  let G := CornerPlan.plan e (elapsed P S) X hl
  by_cases hp : G.Located R ∧ G.cuts.Nonempty ∧ ∀ i, i ∉ directSet e (elapsed P S) X →
      X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts
  · by_cases I : Mesh.Seed P S e X l
    · filter_upwards [seed_domain I] with d hd _ _ _ using hd
    have hm : ∃ i, G.entering i ≠ G.leaving i := by
      by_contra! ha
      exact I ⟨hl,hp.1,ha,hp.2.1,fun i hi => hp.2.2 i (Finset.mem_compl.mp hi)⟩
    filter_upwards [rapid hl hp.1 hp.2.2 hm] with d h _ _ _ Y Z F w he ℓ hw hx m ht hd V ho C D hc hd' hb
    rw [dif_neg I]
    exact h F w he hw hx m ht hd V ho hc hd' hb
  exact Eventually.of_forall fun _ a b c => (hp ⟨a,b,c⟩).elim

theorem choose_mesh (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ht : P.t+P.t < 1/2) :
    ∃ ρ : Accuracy P, (∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) ∧ Resolves ℓ ρ ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab},
        4*Y.ε ≤ ℓ → Y.ShortPair Z η → Ready Y Z ℓ η ρ := by
  apply Stage.select h₅ hℓ (uniform P ℓ)
  intro S e X hx
  exact (Mobile.varying_rate h₅ ht hℓ hx).and
    ((disks_small h₅ hℓ hx).and (tests_small P S e X))


end Polygon.Transfer.NormalForm.Sectors.Unfold
