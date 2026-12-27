import Polygon.OrbitDensityFull

/-! # One cutoff for the mass and the coefficient of its stationary expansion -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
open Metric Coherent.Moving
variable {e : Fin (S.degree+1) → Fin N} {X : Fin (S.degree+1) → Plane}
    {l : Fin (S.degree+1) → Beam.Image}

namespace Seed
variable (I : Seed P S e X l)

variable (F : Mobile Y Z) (hw : Y.A.edge ∘ w = e)
    (m : Fin (S.degree+1) → Option (Fin N)) (a : ℝ)
    (V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X)) (C D : Cutoff)

def Certified : Prop :=
  let c := I.atWord hw
  ∃ (W : Y.SeriesBundle Z c.S c.w c.J) (b : c.Field → ℝ),
    (∀ x, c.Subordinate (c.boxFor x) W C D (c.wallGate F m a) b) ∧
    HasCompactSupport b ∧ c.Full C D (c.wallGate F m a) b ∧
    ∀ x : space N, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ k v,
      c.sectionSymbol x W C D k (c.wallGate F m a) b (h,s) v =
        (a:ℂ) * Unfold.gate F w m (h • s • x) v.1 *
          Y.freeInterpolation S w (directSet e (elapsed P S) X) V l C D k (h,h • s • x,v)

set_option maxHeartbeats 1500000 in
lemma certify {δ r : ℝ} (hd : 0 < δ) (hr : 2*δ < r)
    (hs : ∀ j, Y.A.supports (w j) ⊆ closedBall (X j) δ)
    (hm : ∀ j i, m j = some i → X j ∈ Shear.Billiard.edge 0 i)
    (ht : ∀ i, diskChart 0 R (X i) r (m i))
    (hu : ∀ v ∈ closedBall (X,(1:Samples S.degree)) (2*δ),
        ∀ᶠ y in 𝓝 v, (I.atWord hw).Good ((I.atWord hw).boxFor 0) y)
    (ho : ∀ i hi, (V i hi).OpenTable) (hc : Away C) (hd' : Away D) (hb : Mesh.InBand C D δ) :
    I.Certified F hw m a V C D := by
  obtain ⟨W,hW,he⟩ := transport (I.direct hw) V ho
  obtain ⟨b,A,hb',hA,hu⟩ := (I.atWord hw).full_symbol F (I.room_at hw) (I.unit hw) a
    (by positivity : 0 < 2*δ) (by linarith : δ ≤ 2*δ/2) hr hs hm ht hu W hW hc hd' hb
  refine ⟨W,b,A,hb',hA,fun x => ?_⟩
  filter_upwards [hu x] with h hh s hs' k v
  exact (hh s hs' k v).trans (congrArg
    (fun u : ℂ => (a:ℂ) * Unfold.gate F w m (h • s • x) v.1 * u)
    (congrFun (he l C D k) (h,h • s • x,v)))


lemma Certified.realized {I : Seed P S e X l} {F : Mobile Y Z} {hw : Y.A.edge ∘ w = e}
    {m : Fin (S.degree+1) → Option (Fin N)} {a : ℝ}
    {V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X)} {C D : Cutoff}
    (A : I.Certified F hw m a V C D) : I.Realized F hw m a V C D := by
  obtain ⟨W,b,h,hb,_,he⟩ := A
  exact ⟨W,b,h,hb,he⟩

set_option maxHeartbeats 1300000 in
theorem certified :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S)
      (hw : e = Y.A.edge ∘ w) {ℓ : ℝ}, w ∈ Y.surviving ℓ Z S → Y.Centered S w X δ →
      ∀ m : Fin (S.degree+1) → Option (Fin N),
        (∀ j i, m j = some i → X j ∈ Shear.Billiard.edge 0 i) →
        (∀ i, diskChart 0 R (X i) (4*δ) (m i)) →
      ∀ V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X),
        (∀ i hi, (V i hi).OpenTable) →
      ∀ {C D : Cutoff}, Away C → Away D → Mesh.InBand C D δ →
        I.Certified F hw.symm m (Unfold.weight m) V C D := by
  filter_upwards [I.uniform,self_mem_nhdsWithin] with δ hu (hd : 0 < δ)
    Y Z F w hw ℓ hw' hx m hm ht V ho C D hc hd' hb
  exact I.certify F hw.symm m _ V C D hd (by linarith : 2*δ < 4*δ)
    ((I.atWord hw.symm).centered_disks hx hw') hm ht (hu _ _ hw.symm 0) ho hc hd' hb

variable {I : Seed P S e X l} {F : Mobile Y Z} {hw : Y.A.edge ∘ w = e}
    {m : Fin (S.degree+1) → Option (Fin N)}
    {V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X)}

set_option maxHeartbeats 1300000 in
theorem Certified.mass (A : I.Certified F hw m (Unfold.weight m) V C D) :
    let c := I.atWord hw
    ∃ (W : Y.SeriesBundle Z c.S c.w c.J) (b : c.Field → ℝ),
      (∀ x, c.Subordinate (c.boxFor x) W C D (c.wallGate F m (Unfold.weight m)) b) ∧
      HasCompactSupport b ∧ c.Full C D (c.wallGate F m (Unfold.weight m)) b ∧
      ∀ x : space N, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ k,
        c.mass x (c.sectionSymbol x W C D k (c.wallGate F m (Unfold.weight m)) b) h s =
          Unfold.mass F S w X (directSet e (elapsed P S) X) m V l C D x k h s := by
  obtain ⟨W,b,hs,hb,hA,he⟩ := A
  refine ⟨W,b,hs,hb,hA,fun x => ?_⟩
  filter_upwards [he x] with h hh s hs' k
  unfold Center.mass Unfold.mass
  rw [I.direct hw,funext (I.action hw (h • s • x)),funext (hh s hs' k)]
  rfl

end Seed
end Mesh
end Polygon.Transfer.NormalForm.Sectors
