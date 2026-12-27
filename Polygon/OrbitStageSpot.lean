import Polygon.OrbitStageMesh
import Polygon.OrbitMobileReject
import Polygon.OrbitRouteSparse

/-! # A common centre for each surviving word

The data at a centre include every permitted direct-image choice,
including words at a geometric tip. -/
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

open Mesh

structure Spot (Y : Mesh P) (Z : Slab) (ℓ η : ℝ) (ρ : Accuracy P)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) where
  high : 5 ≤ n
  pos : 0 < ℓ
  short : Y.ShortPair Z η
  center : Fin (S.degree+1) → Plane
  reference : Reference P ℓ S (Y.A.edge ∘ w) center
  d : ℝ
  margin : η < d
  space : d ≤ ρ S (Y.A.edge ∘ w) center
  width : d ≤ (Mobile.width_exists high pos reference).choose
  cl : ∀ i, dist (center i) (Y.A.c (w i)) ≤ P.radius
  support : ∀ i, Y.A.supports (w i) ⊆ closedBall (center i) d

def Ready (Y : Mesh P) (Z : Slab) (ℓ η : ℝ) (ρ : Accuracy P) :=
  ∀ S, ∀ w ∈ Y.surviving ℓ Z S, Nonempty (Spot Y Z ℓ η ρ S w)

theorem ready (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab},
      4 * Y.ε ≤ ℓ → Y.ShortPair Z η → Ready Y Z ℓ η ρ := by
  filter_upwards [resolve h₅ ℓ _ (scale_pos h₅ hℓ ρ hρ)]
    with η hu Y Z hε hs S w hw
  obtain ⟨X,hx,hd,hc⟩ := hu hε hs S w hw
  let d := scale h₅ hℓ ρ S (Y.A.edge ∘ w) X
  have hb : d ≤ (Mobile.width_exists h₅ hℓ hx).choose ∧ d ≤ P.radius/2 ∧
      d ≤ ρ S (Y.A.edge ∘ w) X := by
    unfold d
    rw [scale,dif_pos hx]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩
  have hh : Y.Centered S w X d := fun v hv => mem_closedBall.mpr (hc v hv).le
  refine ⟨⟨h₅,hℓ,hs,X,hx,d,hd,hb.2.2,hb.1,?_,hh.full_support hw⟩⟩
  obtain ⟨v,hv⟩ := Y.realizes hw
  intro i
  have h₁ := mem_closedBall.mp (hh.full_support hw i (hv i))
  have h₂ := mem_closedBall.mp (Y.fine.support _ (hv i))
  change η < d at hd
  linarith [dist_triangle (Y.A.c (w i)) (v i) (X i),dist_comm (X i) (Y.A.c (w i)),
    dist_comm (v i) (Y.A.c (w i)),hs.1,hb.2.1]

namespace Spot
variable {ρ : Accuracy P} (A : Spot Y Z ℓ η ρ S w)

def free := directSet (Y.A.edge ∘ w) (elapsed P S) A.center

def LegalAt := ∀ i, i ∉ A.free → CornerPlan.Strict (Y.A.edge ∘ w) A.center i

def sheet := sheets (Y.A.edge ∘ w) (elapsed P S) A.center

theorem centered : Y.Centered S w A.center A.d := by
  intro v hv
  exact mem_closedBall.mpr ((dist_pi_le_iff ((Y.positive.trans A.short.1).trans A.margin).le).mpr
    (fun i => mem_closedBall.mp (A.support i (hv i))))

theorem located (C : CornerPlan (Y.A.edge ∘ w) (elapsed P S) A.center) : C.Located R :=
  CornerPlan.located A.high A.pos A.reference A.cl C

def window (ha : A.LegalAt) : Mobile.WindowData Y Z S w where
  center := A.center
  clearance := ℓ
  high := A.high
  pos := A.pos
  reference := A.reference
  near := fun _ hv => closedBall_subset_closedBall A.width (A.centered _ hv)
  short := A.short.relax (A.margin.le.trans A.width)
  support := fun i => (A.support i).trans (closedBall_subset_closedBall A.width)
  legal := ha

theorem shielded (i) (hi : i ∉ A.free) (hc : CornerPlan.Strict (Y.A.edge ∘ w) A.center i) :
    Y.Shielded Z S w i := by
  have h := (Mobile.width_exists A.high A.pos A.reference).choose_spec.2.2 i hi hc
  obtain ⟨V,hv,hr⟩ := h
  have hm := A.short.narrow (A.margin.le.trans A.width) S w A.center
  refine ⟨_,V,(hm i).1,hv,?_⟩
  filter_upwards [hr] with z hz x hx y hy
  exact hz x (closedBall_subset_closedBall A.width (A.support _ hx)) y
    (closedBall_subset_closedBall A.width (A.support _ hy))

end Spot

end Stage
end Polygon.Transfer.NormalForm.Sectors
