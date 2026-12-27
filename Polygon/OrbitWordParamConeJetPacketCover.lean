import Polygon.OrbitRouteWallCover
import Polygon.OrbitWordParamConeJetPacketFold

/-! # Geometry for localizing a packet at one open face -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real Filter Topology Set MeasureTheory Metric OrbitMark Tail.Fan Cone Hexagon.Packet.Spectral
open Shear.Billiard
variable {n : ℕ} [NeZero n] {K Q : Body} {z : space n} {i j : Fin n}
    {p x c : Plane} {r R : ℝ}


def FoldedDisk (z : space n) (K : Body) (i : Fin n) (e : Bool) (x : Plane) (r : ℝ) :=
  ∀ p ∈ ball x r, (p ∈ K.pts ∨ mirror z i e p ∈ K.pts) ∧
    dist p (mirror z i e p) < 4*r

theorem folded_cover (H : Arena z K) (hf : FlatDisk z K x r)
    (hc : Q.pts = NormalForm.Sectors.corner (displaced z) i c R)
    (hg : Agreement K Q c R) (hd : dist x c + r ≤ R) :
    ball x r ⊆ interior K.pts ∨
      ∃ e, FoldedDisk z K i e x r ∧ ∀ g : Plane → ℂ, Function.support g ⊆ ball x r → Covered z K i e g := by
  rcases hf with hi|⟨j,p,hp,hpx,he⟩
  · exact .inl hi
  have hh : dist p c < R := by linarith [dist_triangle p x c,mem_ball.mp hpx]
  obtain ⟨e,rfl⟩ := incident H hp hc hg hh
  refine .inr ⟨e,?_,?_⟩
  · intro q hq
    obtain ⟨hk,_,hr,_⟩ := he q hq
    refine ⟨(le_total (face z (side i e) q) 1).imp hk.mpr hr.mpr,?_⟩
    have h₀ : mirror z i e p = p := reflect_fixed hp
    have h₁ : dist (mirror z i e q) p = dist q p := by
      exact (congrArg (dist (mirror z i e q)) h₀.symm).trans ((mirror z i e).dist_eq q p)
    linarith [dist_triangle q p (mirror z i e q),dist_comm p (mirror z i e q),
      dist_triangle q x p,dist_comm x p,mem_ball.mp hq,mem_ball.mp hpx]
  intro g hs y hy
  obtain ⟨hk,hi,_,hr,hb⟩ := he y (hs hy)
  rcases lt_trichotomy (face z (side i e) y) 1 with h|h|h
  · exact .inl ⟨hi.mpr h,fun h' => h.not_gt (hr.mp h')⟩
  · exact .inr (.inr (hb ⟨subset_closure (hk.mpr h.le),fun h' => h.not_lt (hi.mp h')⟩).2)
  exact .inr (.inl ⟨fun h' => h.not_gt (hi.mp h'),hr.mpr h⟩)

theorem FoldedDisk.mem {e : Bool} {U : Set Plane} (H : FoldedDisk z K i e x r) (hy : p ∈ ball x r)
    (hu : p ∈ U) (hu' : dist p (mirror z i e p) < 4*r → mirror z i e p ∈ U) :
    p ∈ foldedSupport z i e K U := by
  obtain ⟨hk,hr⟩ := H p hy
  exact hk.imp (fun h => ⟨hu,h⟩) (fun h => ⟨hu' hr,h⟩)

end Polygon.Transfer.NormalForm.Sectors.Wall
