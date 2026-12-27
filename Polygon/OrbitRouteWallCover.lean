import Polygon.OrbitRouteWallPairing

/-! # A transported packet meets at most one incident wall -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real Filter Topology Set MeasureTheory Metric OrbitMark Tail.Fan Cone Hexagon.Packet.Spectral
open Shear.Billiard
variable {n : ℕ} [NeZero n] {K Q : Body} {z : space n} {i j : Fin n}
    {p x c : Plane} {r R : ℝ}

lemma incident (H : Arena z K) (hp : p ∈ edge z j)
    (hc : Q.pts = NormalForm.Sectors.corner (displaced z) i c R)
    (hg : Agreement K Q c R) (hd : dist p c < R) : ∃ e : Bool, j = side i e := by
  by_cases hi : j = i
  · exact ⟨false,hi⟩
  by_cases hi' : j = i+1
  · exact ⟨true,hi'⟩
  apply False.elim
  apply (H.edge_mem hp).2
  apply (hg p hd).mpr
  rw [mem_interior_iff_mem_nhds,hc]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hd),
    (face z i).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds (H.hit_strict hi hp)),
    (face z (i+1)).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds (H.hit_strict hi' hp))]
    with q hq h₁ h₂ using ⟨ball_subset_closedBall hq,h₁.le,h₂.le⟩

theorem cover (H : Arena z K) (hf : FlatDisk z K x r)
    (hc : Q.pts = NormalForm.Sectors.corner (displaced z) i c R)
    (hg : Agreement K Q c R) (hd : dist x c + r ≤ R) :
    ball x r ⊆ interior K.pts ∨
      ∃ e, ∀ g : Plane → ℂ, Function.support g ⊆ ball x r → Covered z K i e g := by
  rcases hf with hi|⟨j,p,hp,hpx,he⟩
  · exact .inl hi
  have hh : dist p c < R := by linarith [dist_triangle p x c,mem_ball.mp hpx]
  obtain ⟨e,rfl⟩ := incident H hp hc hg hh
  refine .inr ⟨e,?_⟩
  intro g hs y hy
  obtain ⟨hk,hi,_,hr,hb⟩ := he y (hs hy)
  rcases lt_trichotomy (face z (side i e) y) 1 with h|h|h
  · exact .inl ⟨hi.mpr h,fun h' => h.not_gt (hr.mp h')⟩
  · exact .inr (.inr (hb ⟨subset_closure (hk.mpr h.le),fun h' => h.not_lt (hi.mp h')⟩).2)
  exact .inr (.inl ⟨fun h' => h.not_gt (hi.mp h'),hr.mpr h⟩)

end Polygon.Transfer.NormalForm.Sectors.Wall
