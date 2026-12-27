import Polygon.OrbitEscapeClockUnique

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

namespace Clock
variable {l' : Fin (S.degree+1) → Beam.Image}
    (I : Mesh.Seed P S (Y.A.edge ∘ w) X l) (I' : Mesh.Seed P S (Y.A.edge ∘ w) X l')

include I I' in
lemma corner_unique (j) (hj : j ∉ directSet (Y.A.edge ∘ w) (elapsed P S) X) : l j = l' j := by
  have ha := Fintype.mem_piFinset.mp I.hl j
  have hb := Fintype.mem_piFinset.mp I'.hl j
  simp only [Beam.labels,if_neg hj,Finset.mem_singleton] at ha hb
  exact ha.trans hb.symm

include I I' in
lemma outgoing (j) (hj : j ∈ directSet (Y.A.edge ∘ w) (elapsed P S) X)
    (hp : l (previous j) = l' (previous j)) :
    endpoint (leg Y S w X j) (l j) = endpoint (leg Y S w X j) (l' j) := by
  have hb : I.G.entering (previous j) = I'.G.entering (previous j) := by
    simp only [Seed.G,entering,CornerPlan.before,CornerPlan.plan,developments,hp]
  rw [I.aligned,I'.aligned] at hb
  rw [leaving,leaving,CornerPlan.after,CornerPlan.after,
    show previous j + 1 = j by rw [previous_sub,sub_add_cancel],
    if_neg (show j ∉ I.G.cuts from Finset.notMem_compl.mpr hj),
    if_neg (show j ∉ I'.G.cuts from Finset.notMem_compl.mpr hj)] at hb
  have ha := I.located.direct_time j (Finset.notMem_compl.mpr hj)
  have hc := I'.located.direct_time j (Finset.notMem_compl.mpr hj)
  rw [dist_eq_norm] at ha hc
  have hh := congrArg (fun x : Plane => elapsed P S j • x) hb
  conv_lhs at hh => rw [←ha,Angular.radial]
  conv_rhs at hh => rw [←hc,Angular.radial]
  exact sub_left_inj.mp hh

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
