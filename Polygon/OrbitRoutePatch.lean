import Polygon.OrbitRouteBoundary
import Polygon.OrbitRouteStationary

/-! # A nonapical contact in a comparison ball is on an open polygon side -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Metric Tail.Fan OrbitMark OrbitFactor CornerRate Tangential
open Hexagon.Packet.Spectral Shear Shear.Billiard
variable {n : ℕ} [NeZero n] {z : space n} {K Q : Body} {i j : Fin n}
    {p c : Plane} {R : ℝ}

def PatchFaces (K : Body) (z : space n) (i j : Fin n) (c : Plane) (R : ℝ) :=
  ∀ p, dist p c < R →
    Tangential.face (theta z i) p ≤ CornerRate.support K.pts (theta z i) →
    Tangential.face (theta z j) p ≤ CornerRate.support K.pts (theta z j) → p ∈ K.pts

lemma PatchFaces.swap (h : PatchFaces K z i j c R) : PatchFaces K z j i c R :=
  fun p hp hj hi => h p hp hi hj

private lemma closed_patch (h : Agreement K Q c R) (hp : dist p c < R) (hq : p ∈ Q.pts) :
    p ∈ K.pts := by
  have hu : p ∈ closure (interior Q.pts) := by
    rw [Q.convex.closure_interior_eq_closure_of_nonempty_interior Q.inside]
    exact subset_closure hq
  apply K.compact.isClosed.closure_eq.subset
  apply _root_.mem_closure_iff.mpr
  intro s hs hv
  obtain ⟨y,⟨hy,hd⟩,he⟩ := _root_.mem_closure_iff.mp hu (s ∩ ball c R)
    (hs.inter isOpen_ball) ⟨hv,mem_ball.mpr hp⟩
  exact ⟨y,hy,interior_subset ((h y (mem_ball.mp hd)).mpr he)⟩

lemma Layout.Valid.patch {A : Layout n} (h : A.Valid K (displaced z) R)
    (G : Tail.Fan.NormalData K z) (a : Fin A.count) :
    PatchFaces K z (A.edge a) (A.edge a+1) (A.c a) (3*R) := by
  obtain ⟨Q,hQ,ha⟩ := h.2.2 a
  intro p hp hi hj
  apply closed_patch ha hp
  rw [hQ]
  exact ⟨mem_closedBall.mpr hp.le,by rw [mem_setOf_eq,line_face G,div_le_one (G.positive _)];exact hi,
    by rw [mem_setOf_eq,line_face G,div_le_one (G.positive _)];exact hj⟩

lemma PatchFaces.edge (h : PatchFaces K z i j c R) (H : Arena z K)
    (G : Tail.Fan.NormalData K z) (hp : dist p c < R)
    (hi : Tangential.face (theta z i) p = CornerRate.support K.pts (theta z i))
    (hj : Tangential.face (theta z j) p < CornerRate.support K.pts (theta z j)) :
    p ∈ Billiard.edge z i := by
  have hm := h _ hp hi.le hj.le
  have he : Billiard.face z i p = 1 := by
    rw [Billiard.face,line_face G,hi,div_self (G.positive _).ne']
  have hs : ∀ᶠ t : ℝ in 𝓝 0, p + t • movedSide i z ∈ K.pts := by
    have ht : ContinuousAt (fun t : ℝ => p + t • movedSide i z) 0 := by fun_prop
    have hu := (Tangential.face (theta z j)).continuous_of_finiteDimensional.continuousAt.comp ht
    filter_upwards [(ht.dist continuousAt_const).eventually
      (gt_mem_nhds (show dist (p + (0:ℝ) • movedSide i z) c < R by simpa)),
      hu.eventually (gt_mem_nhds (show Tangential.face (theta z j)
        (p + (0:ℝ) • movedSide i z) < _ by simpa using hj))] with t ht' hu'
    apply h _ ht' _ hu'.le
    rw [map_add,map_smul,smul_eq_mul,show Tangential.face (theta z i) (movedSide i z) = 0
      from chord_face G i,mul_zero,add_zero,hi]
  have hne : p ∉ K.pts.extremePoints ℝ := by
    intro hex
    obtain ⟨t,ht,h₁,h₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((hs.and ((continuous_neg.tendsto (0:ℝ)).eventually (by simpa using hs))).filter_mono
        nhdsWithin_le_nhds)).exists
    have hb : p ∈ openSegment ℝ (p+t • movedSide i z) (p+(-t) • movedSide i z) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
    have hd := hex.2 h₁ h₂ hb
    have hh : 0 < ‖movedSide i z‖ :=
      (G.side_pos i).trans_eq ((G.length i).symm.trans (chord_tangent G i))
    exact smul_ne_zero ht.ne' (norm_pos_iff.mp hh) (by simpa using hd.symm)
  rcases H.active hm he with hh|hh|hh
  · exact (hne (hh.symm ▸ H.vertex i)).elim
  · exact (hne (hh.symm ▸ H.vertex (i+1))).elim
  exact hh

end Polygon.Transfer.NormalForm.Sectors
