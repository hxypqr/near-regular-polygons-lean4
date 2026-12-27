import Polygon.OrbitUnfoldTrace
import Polygon.OrbitDensityAmount
import Polygon.OrbitEscapeRapid

/-! # Local tests on all labels before choosing the spatial mesh -/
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

def domains (P : Subdivision hn hR L₀) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin n) (X : Fin (S.degree+1) → Plane)
    (l : Fin (S.degree+1) → Beam.Image) (d : ℝ) :=
  let J := directSet e (elapsed P S) X
  ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S)
    (hw : e = Y.A.edge ∘ w) {ℓ : ℝ}, w ∈ Y.surviving ℓ Z S → Y.Centered S w X d →
    ∀ m : Fin (S.degree+1) → Option (Fin n),
      (∀ j i, m j = some i → X j ∈ edge 0 i) →
      (∀ i, diskChart 0 R (X i) (4*d) (m i)) →
    ∀ V : Y.SeriesBundle Z S w J, (∀ i hi, (V i hi).OpenTable) →
    ∀ {C D : Cutoff}, Away C → Away D → Mesh.InBand C D d →
      if I : Mesh.Seed P S e X l then I.Certified F hw.symm m (weight m) V C D
      else ∀ (x : space n) (k : ℕ) (q : ℝ), Rate q (mass F S w X J m V l C D x k)

def tests (P : Subdivision hn hR L₀) : Stage.Test P :=
  fun S e X d => ∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X,
    (CornerPlan.plan _ _ _ hl).Located R →
    (CornerPlan.plan _ _ _ hl).cuts.Nonempty →
    (∀ i, i ∉ directSet e (elapsed P S) X →
      X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts) → domains P S e X l d

lemma seed_domain (I : Mesh.Seed P S e₀ X l) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), domains P S e₀ X l d := by
  filter_upwards [I.certified] with d h Y Z F w hw ℓ hw' hx m hm ht V ho C D hc hd hb
  rw [dif_pos I]
  exact h F w hw hw' hx m hm ht V ho hc hd hb

def uniform (P : Subdivision hn hR L₀) (ℓ : ℝ) : Stage.Test P :=
  fun S e X d => Stage.elimination P ℓ S e X d ∧ disks P S e X d ∧ tests P S e X d

def Resolves (ℓ : ℝ) (ρ : Accuracy P) :=
  ∀ S e X, Reference P ℓ S e X → ∀ d ∈ Ioc 0 (ρ S e X), uniform P ℓ S e X d

theorem Resolves.disperses (h : Resolves ℓ ρ) : Stage.Disperses ℓ ρ :=
  fun _ _ _ hx _ hd => (h _ _ _ hx _ hd).1

theorem sheet_of (A : Stage.Spot Y Z ℓ η ρ S w) (h : Resolves ℓ ρ) :
    A.d ≤ P.t/8 ∧ ∃ m, Sheet A m :=
  (A.test (T:=uniform P ℓ) h).2.1

lemma atlas (hf : A.Fixed r) (hr : 0 < r) (h : Resolves ℓ ρ) (hl : l ∈ A.sheet) :
    domains P S (Y.A.edge ∘ w) A.center l A.d := by
  apply (A.test (T:=uniform P ℓ) h).2.2 l hl (A.located _)
  · exact Finset.card_pos.mp (show 0 < A.freeᶜ.card by rw [hf.2.2.1]; exact hr)
  exact hf.2.2.2


end Polygon.Transfer.NormalForm.Sectors.Unfold
