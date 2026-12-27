import Polygon.OrbitStageUniform
import Polygon.OrbitEscapeFilter

/-! # Uniform decomposition of the actual trace into stationary terms

All meshes satisfying the common tolerance use the same decay tests,
regardless of the deformation, spectral windows and expansion order. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Mesh CornerRate
def elimination (P : Subdivision hn hR L) (ℓ : ℝ) : Test P :=
  fun S e X d =>
    ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
      e = Y.A.edge ∘ w → w ∈ Y.surviving ℓ Z S → Y.Centered S w X d → Y.ShortPair Z d →
      ∀ {C D : Cutoff}, Surrounds D C → Mesh.InBand C D d →
      ∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X, (plan _ _ _ hl).Located R →
      (plan _ _ _ hl).Varies R → ∀ x q,
        Rate q (F.signedValue C D S w X (directSet e (elapsed P S) X) l x)

def Disperses (ℓ : ℝ) (ρ : Accuracy P) :=
  ∀ S e X, Reference P ℓ S e X → ∀ d ∈ Ioc 0 (ρ S e X), elimination P ℓ S e X d

theorem decay (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ht : P.t+P.t < 1/2) :
    ∃ ρ : Accuracy P, (∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) ∧ Disperses ℓ ρ ∧
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab},
      4 * Y.ε ≤ ℓ → Y.ShortPair Z η → Ready Y Z ℓ η ρ :=
  select h₅ hℓ (elimination P ℓ) (fun _ _ _ hx => Mobile.varying_rate h₅ ht hℓ hx)

abbrev Coeff := space

namespace Spot

variable {ρ : Accuracy P} {ι : Type} {C D : Cutoff}
    (A : Spot Y Z ℓ η ρ S w) (hd : Disperses ℓ ρ) (hw : w ∈ Y.surviving ℓ Z S)
    (F : Mobile Y Z) (hc : Away C) (H : Surrounds D C) (hb : Mesh.InBand C D A.d)
    (b : HilbertBasis ι ℂ Ambient)
include hd hw H hb

theorem eliminate (l) (hl : l ∈ A.sheet) (hv : (plan _ _ _ hl).Varies R)
    (x : Coeff n) (q : ℝ) :
    Rate q (F.signedValue C D S w A.center A.free l x) :=
  A.test (T:=elimination P ℓ) hd F w rfl hw A.centered A.small H hb l hl (A.located _) hv x q

include hc b
theorem varying_rate (hv : A.Varying) (x : Coeff n) (q : ℝ) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w)) := by
  have hp := (Mobile.width_exists A.high A.pos A.reference).choose_spec.2.1.1
  have hcen : Y.Centered S w A.center (Mobile.width_exists A.high A.pos A.reference).choose :=
    fun _ hu => closedBall_subset_closedBall A.width (A.centered _ hu)
  have h := F.signed_expansion b hc H hcen hp
    (A.short.narrow (A.margin.le.trans A.width) S w A.center) x q
  have hg (l) (hl : l ∈ Y.mixedLabels S w A.center A.free) :
      Rate q (F.signedValue C D S w A.center A.free l x) :=
    A.eliminate hd hw F H hb l hl (hv l hl) x q
  simpa only [free,sub_add_cancel] using h.add (Rate.sum _ _ hg)

theorem filtered_rate (ha : A.LegalAt) (x : Coeff n) (q : ℝ) {k : ℕ} (hk : q ≤ k) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      ∑ l ∈ A.sheet.filter (Mobile.atRest (P:=P) S (Y.A.edge ∘ w) A.center),
        F.cyclicValue S w A.center A.free (A.window ha).series l C D x (truncationOrder S k) h s) := by
  have hp := (Mobile.width_exists A.high A.pos A.reference).choose_spec.2.1.1
  apply F.cyclic_filter A.high b hc H (A.window ha).near hp
    ((A.window ha).short.narrow le_rfl S w A.center) (A.window ha).series x q hk
    (Mobile.atRest (P:=P) S (Y.A.edge ∘ w) A.center)
  intro l hl hn
  exact A.eliminate hd hw F H hb l hl (by_contra fun hv => hn fun _ => hv) x q

end Spot

end Stage
end Polygon.Transfer.NormalForm.Sectors
