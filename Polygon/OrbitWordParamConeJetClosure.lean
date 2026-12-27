import Polygon.OrbitWordParamConeJetProduct
import Polygon.OrbitHexWaveSommerfeldDirectionsChart

/-! # Compact spatial charts up to the side walls of a strict sector -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}

open Annulus

def signedReads (b : Bool) (u : Scene) : Rays :=
  ((π-u.1,signedAngle (branch u.2.1) (branch u.2.2) b),(‖u.2.1‖,‖u.2.2‖))

lemma signedReads_eq {u : Scene} (hu : Inside u) (b : Bool) :
    signedReads b u = reads b u := by
  simp only [signedReads,reads,physicalRays,branch_eq hu.1 hu.2.1,branch_eq hu.1 hu.2.2]

lemma signedReads_smooth (b : Bool) {u : Scene} (hx : u.2.1 ∈ polarDomain)
    (hy : u.2.2 ∈ polarDomain) : ContDiffAt ℝ ∞ (signedReads b) u := by
  have hr : u.2.1 ≠ 0 := fun h => by simp [polarDomain,h] at hx
  have hs : u.2.2 ≠ 0 := fun h => by simp [polarDomain,h] at hy
  have h₁ : ContDiffAt ℝ ∞ (fun q : Scene => branch q.2.1) u :=
    (branch_smooth hx).comp u (f:=fun q : Scene => q.2.1) contDiffAt_snd.fst
  have h₂ : ContDiffAt ℝ ∞ (fun q : Scene => branch q.2.2) u :=
    (branch_smooth hy).comp u (f:=fun q : Scene => q.2.2) contDiffAt_snd.snd
  have hg : ContDiffAt ℝ ∞ (fun q : Scene => signedAngle (branch q.2.1) (branch q.2.2) b) u :=
    by cases b; exact h₁.sub h₂; exact h₁.add h₂
  exact ((contDiffAt_const.sub contDiffAt_fst).prodMk hg).prodMk
    ((contDiffAt_snd.fst.norm ℝ hr).prodMk (contDiffAt_snd.snd.norm ℝ hs))

variable {X Y : Set Plane} {a : ℝ}

def supportBox (i : Fin N) (X Y : Set Plane) (a : ℝ) : Set (SceneDomain N) :=
  (closedBall 0 a ×ˢ X ×ˢ Y) ∩ {u | Inside (siteScene i u)}

lemma supportBox_compact (hX : IsCompact X) (hY : IsCompact Y) :
    IsCompact (closure (supportBox i X Y a)) :=
  ((isCompact_closedBall (0:space N) a).prod (hX.prod hY)).of_isClosed_subset
    isClosed_closure (closure_minimal inter_subset_left
      (isClosed_closedBall.prod (hX.isClosed.prod hY.isClosed)))

lemma closure_value {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Set E} {B : Set F} {f : E → F} {u : E}
    (hu : u ∈ closure A) (hf : ContinuousAt f u) (hb : IsClosed B)
    (he : MapsTo f A B) : f u ∈ B := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hu
  exact hb.mem_of_tendsto hf.continuousWithinAt (mem_of_superset self_mem_nhdsWithin he)

lemma supportBox_polar {u : SceneDomain N} (hu : u ∈ closure (supportBox i X Y a))
    (hc : ContinuousAt (siteScene i) u)
    (hr : 0 < ‖(siteScene i u).2.1‖) (hs : 0 < ‖(siteScene i u).2.2‖) :
    (siteScene i u).2.1 ∈ polarDomain ∧ (siteScene i u).2.2 ∈ polarDomain := by
  have hf : Continuous (fun x : Plane => x 0) := by fun_prop
  have hx : (siteScene i u).2.1 0 ≤ 0 :=
    closure_value (f:=fun v => (siteScene i v).2.1 0) (B:=Iic (0:ℝ)) hu
      (hf.continuousAt.comp hc.snd.fst) isClosed_Iic
      (fun _ hv => (cone_left hv.2.2.1).le)
  have hy : (siteScene i u).2.2 0 ≤ 0 :=
    closure_value (f:=fun v => (siteScene i v).2.2 0) (B:=Iic (0:ℝ)) hu
      (hf.continuousAt.comp hc.snd.snd) isClosed_Iic
      (fun _ hv => (cone_left hv.2.2.2).le)
  exact ⟨hx.trans_lt hr,hy.trans_lt hs⟩

end Polygon.Transfer.NormalForm.Sectors
