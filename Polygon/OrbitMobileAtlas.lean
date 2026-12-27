import Polygon.OrbitMobileStationary

/-! # Simultaneous chart selection before choosing a finite partition -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


open MeasureTheory Hexagon.Packet CornerRate
open scoped ContDiff


namespace Mesh

structure Center (Y : Mesh P) where
  S : Window.Schedule (P.n+1)
  w : Y.SlotWord S
  V : Fin (S.degree+1) → Plane
  l : Fin (S.degree+1) → Beam.Image
  hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) V
  located : (plan _ _ _ hl).Located R
  fixed : ¬(plan _ _ _ hl).Varies R
  inside : ∀ i, V i ∈ interior R.pts
  corner : (plan _ _ _ hl).cuts.Nonempty
  p : Samples S.degree
  pos : ∀ i, 0 < p i

namespace Center
variable (c : Y.Center)
abbrev A := plan _ _ _ c.hl
abbrev J := directSet (Y.A.edge ∘ c.w) (elapsed P c.S) c.V
abbrev F := frame c.V c.A.entering c.located.unit
abbrev order := c.A.cuts.card
abbrev Symbol := ℝ × ℝ → CycleSpace c.S.degree → ℂ

structure Box where
  b : Samples c.S.degree
  D : Longitudinal.Chart c.S.degree (CycleSpace c.S.degree)
  signs : ∀ i, b i ^ 2 = 1
  patch : c.A.Patch b 0 c.p c.F D
  δ : ℝ
  pos : 0 < δ
  K : Set (Variables c.S.degree)
  compact : IsCompact K
  near : K ∈ 𝓝 ((0,c.p),0)
  cover : K ⊆ D.g '' D.U

def Smooth (U : c.Box) (a : c.Symbol) :=
  (∀ q ∈ slab U.δ, ∀ v, ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × Variables c.S.degree => a z.1 (c.F z.2)) (q,v)) ∧
  (∀ q ∈ slab U.δ, tsupport (a q ∘ c.F) ⊆ U.K)

def mass (x : space n) (a : c.Symbol) (h s : ℝ) :=
  physicalMass c.S.degree c.J.card
    (Y.slotPhase c.S c.w c.V c.J c.l (h • s • x)) (a (h,s)) h

def lead (U : c.Box) (x : space n) (a : c.Symbol) (s : ℝ) :=
  (Longitudinal.base c.S.degree) •
    (phase (((c.S.degree:ℝ)+1)*π/4) * ∫ r, c.A.coefficient U.b c.F x a s (axis c.S.degree r))

def Valid (U : c.Box) (x : space n) : Prop :=
  ∀ a : c.Symbol, c.Smooth U a → Rate ((c.order:ℝ)/2)
    (fun h s => c.mass x a h s - h^((c.order:ℝ)/2-1) • c.lead U x a s)

theorem ready (x : space n) : ∃ U : c.Box, c.Valid U x := by
  obtain ⟨b,D,hb,hd,δ,hδ,K,hK,hz,hsub,ht⟩ :=
    open_stationary c.hl c.located c.fixed c.inside c.corner c.pos x
  refine ⟨⟨b,D,hb,hd,δ,hδ,K,hK,hz,hsub⟩,fun a ha => ?_⟩
  obtain ⟨M,hM⟩ := ht a ha.1 ha.2
  refine ⟨M,?_⟩
  filter_upwards [hM] with h hh s hs
  simpa only [mass,lead,mainTerm,smul_smul,mul_comm (Longitudinal.base _)] using hh s hs

end Center

theorem atlas (Y : Mesh P) (x : space n) :
    ∃ U : ∀ c : Y.Center, c.Box, ∀ c : Y.Center, c.Valid (U c) x :=
  Classical.axiomOfChoice (fun c => Center.ready c x)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
