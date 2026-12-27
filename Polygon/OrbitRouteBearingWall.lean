import Polygon.OrbitRouteLiftedGaps

/-! # Angular complements avoid both sides of their actual cone chart -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Set Real OrbitMark Transfer.Ray Metric Filter Topology InnerProductGeometry
open NormalForm.Sectors Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p q c x y : Plane} {i j : Fin n} {r a B t : ℝ}

theorem bearing_ray (ht : 0 < t)
    (he : p - point (i+1) z = t • (q - point (i+1) z)) :
    bearing z i p = bearing z i q := by
  rw [bearing,bearing,azimuth_angle,azimuth_angle,centerFrame,Region.polarFrame,
    Region.polarFrame,he,map_smul,angle_smul_left_of_pos _ _ ht]

lemma Outside.no_ray (h : Outside z i B a p) (hB : 0 ≤ B) (ha : 0 < a)
    (ht : 0 < t) (he : p - point (i+1) z = t • (point j z - point (i+1) z)) : False := by
  classical
  have hm : bearing z i (point j z) ∈ bearings z i B := by
    refine Finset.mem_image.mpr ⟨(j,[]),(charts_finite n B).mem_toFinset.mpr ⟨trivial,?_⟩,rfl⟩
    change (([] : List (Fin n)).length:ℝ) ≤ 2+8/3*(B+1)
    simp only [List.length_nil,Nat.cast_zero]
    linarith
  have hh := h _ hm
  rw [bearing_ray ht he,sub_self,abs_zero] at hh
  exact ha.not_ge hh

lemma Outside.not_tip (h : Outside z i B a p) (hB : 0 ≤ B) (ha : 0 < a) (j : Fin n) :
    p ≠ point j z := by
  intro hp
  exact h.no_ray hB ha (j:=j) one_pos (by rw [hp,one_smul])

lemma Outside.not_incident (h : Outside z i B a p) (hB : 0 ≤ B) (ha : 0 < a) :
    p ∉ edge z i ∧ p ∉ edge z (i+1) := by
  constructor
  · rintro ⟨b,d,hb,hd,he,hp⟩
    apply h.no_ray hB ha (j:=i) hb
    rw [←hp,show d=1-b by linarith]
    module
  rintro ⟨b,d,hb,hd,he,hp⟩
  apply h.no_ray hB ha (j:=i+1+1) hd
  rw [←hp,show b=1-d by linarith]
  module

lemma Outside.no_boundary (h : Outside z i B a p) (H : Arena z K)
    (hB : 0 ≤ B) (ha : 0 < a) {Q : Body}
    (hc : Q.pts = NormalForm.Sectors.corner (Tail.Fan.displaced z) i c r)
    (hg : Agreement K Q c r) (hp : dist p c < r) : p ∉ frontier K.pts := by
  intro he
  obtain ⟨j,hj⟩ := H.frontier_side he (h.not_tip hB ha)
  have hi : j ≠ i := by intro hji;exact (h.not_incident hB ha).1 (hji ▸ hj)
  have hi' : j ≠ i+1 := by intro hji;exact (h.not_incident hB ha).2 (hji ▸ hj)
  apply he.2
  apply (hg p hp).mpr
  rw [mem_interior_iff_mem_nhds,hc]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hp),
    (face z i).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds (H.hit_strict hi hj)),
    (face z (i+1)).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds (H.hit_strict hi' hj))]
    with q hq h₁ h₂ using ⟨ball_subset_closedBall hq,h₁.le,h₂.le⟩

theorem Outside.interior_ball (h : Outside z i B a p) (H : NearTable z K)
    (hB : 0 ≤ B) (ha : a ∈ Ioc (0:ℝ) 1) {Q : Body}
    (hc : Q.pts = NormalForm.Sectors.corner (Tail.Fan.displaced z) i c r)
    (hg : Agreement K Q c r) (hp : p ∈ K.pts) (ht : 0 < t)
    (hv : t ≤ dist p (point (i+1) z)) (hl : dist p c + t*a/8 ≤ r) :
    ball p (t*a/8) ⊆ interior K.pts := by
  have ha' := ha.1
  apply H.disk_inside hp (mem_ball_self (by positivity))
  intro q hq
  have hh := mem_ball.mp hq
  rw [dist_comm] at hh
  have ho := (h.move ht hv ha.2 hh.le).2
  exact ho.no_boundary H.toArena hB (half_pos ha') hc hg
    (by linarith [dist_triangle q p c,dist_comm q p])

end Polygon.Transfer.Shear.Billiard.Angular
