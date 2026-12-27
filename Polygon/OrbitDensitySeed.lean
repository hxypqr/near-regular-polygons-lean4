import Polygon.OrbitDensityActual

/-! # The mesh-independent data of a stationary flat sheet -/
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

/-- This datum mentions neither a spatial mesh nor the direction of motion. -/
structure Seed (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin N) (X : Fin (S.degree+1) → Plane)
    (l : Fin (S.degree+1) → Beam.Image) : Prop where
  hl : l ∈ sheets e (elapsed P S) X
  located : (plan _ _ _ hl).Located R
  aligned : ∀ i, (plan _ _ _ hl).entering i = (plan _ _ _ hl).leaving i
  corner : (plan _ _ _ hl).cuts.Nonempty
  room : ∀ i ∈ (plan _ _ _ hl).cuts, X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts

namespace Seed
variable (I : Seed P S e X l)
abbrev G := plan _ _ _ I.hl

lemma fixed : ¬I.G.Varies R := by
  rintro ⟨i,u,_,hu⟩
  have ht : unitDir (X i - I.G.after i) = -I.G.leaving i := by
    rw [leaving,unitDir,← neg_sub (I.G.after i) (X i),norm_neg,smul_neg]
    rfl
  have he : deriv (fun t : ℝ => broken (I.G.before i) (I.G.after i) (X i + t • u)) 0 =
      inner ℝ (I.G.entering i + unitDir (X i - I.G.after i)) u := by
    rw [inner_add_left]
    exact ((dist_first (I.located.ne_before i) u).add (dist_first (I.located.ne_after i) u)).deriv
  apply hu
  rw [he,ht,show I.G.entering i = I.G.leaving i from I.aligned i,add_neg_cancel,inner_zero_left]

def joined : I.G.Join where
  word := fun _ => []
  short := fun _ => by simp
  ray := fun i s => by rw [show I.G.entering i = I.G.leaving i from I.aligned i];rfl

include I in
lemma relabel (hw : Y.A.edge ∘ w = e) : Seed P S (Y.A.edge ∘ w) X l := by
  subst e;exact I

def atWord (hw : Y.A.edge ∘ w = e) : Y.Center :=
  let J := I.relabel hw
  ⟨S,w,X,l,J.hl,J.located,J.fixed,J.joined,J.corner,1,fun _ => zero_lt_one⟩

lemma flat (hw : Y.A.edge ∘ w = e) : (I.atWord hw).Flat := fun _ => rfl
lemma room_at (hw : Y.A.edge ∘ w = e) :
    (I.atWord hw).Room ((I.atWord hw).V,(I.atWord hw).p) := (I.relabel hw).room
lemma unit (hw : Y.A.edge ∘ w = e) : (I.atWord hw).p = 1 := rfl

end Seed
end Mesh
end Polygon.Transfer.NormalForm.Sectors
