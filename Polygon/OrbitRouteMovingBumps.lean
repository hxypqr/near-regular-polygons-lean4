import Polygon.OrbitRouteMovingNodes

/-! # Radial bumps that commute with all nearby wall reflections

We use a one-dimensional bump composed with the squared distance, so
that invariance under every orthogonal transformation is exact. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.FoldPartition
open Real Filter Topology Metric Set OrbitMark OrbitFactor Shear.Billiard
open scoped ContDiff
variable {n : ℕ} [NeZero n] {R : Body} {A : Layout n}

namespace Node
variable (b : Node A) {z : space n} {x : Plane}


def radial : ContDiffBump (0:ℝ) :=
  ⟨(b.r/2)^2,b.r^2,pow_pos (half_pos b.pos) _,by nlinarith [b.pos]⟩

def val (z : space n) (x : Plane) := b.radial (dist x (b.c z)^2)

lemma smooth_val : ContDiff ℝ ∞ (fun a : space n × Plane => b.val a.1 a.2) := by
  simp only [val,dist_eq_norm,← real_inner_self_eq_norm_sq]
  exact b.radial.contDiff.comp ((contDiff_snd.sub (b.smooth.comp contDiff_fst)).inner ℝ
    (contDiff_snd.sub (b.smooth.comp contDiff_fst)))

lemma nonneg : 0 ≤ b.val z x := b.radial.nonneg

lemma plateau (hx : dist x (b.c z) ≤ b.r/2) : b.val z x = 1 := by
  apply b.radial.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg hx _

lemma outside (hx : b.r ≤ dist x (b.c z)) : b.val z x = 0 := by
  apply b.radial.zero_of_le_dist
  rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ b.pos.le hx _

lemma close : ∀ᶠ z in 𝓝 (0:space n), dist (b.c z) (b.c 0) < b.r/4 :=
  b.smooth.continuous.continuousAt.eventually
    (isOpen_ball.mem_nhds (mem_ball_self (by have := b.pos;positivity : 0 < b.r/4)))

lemma supported : ∀ᶠ z in 𝓝 (0:space n), ∀ x, (A.m b.tag).f x = 0 → b.val z x = 0 := by
  filter_upwards [b.close] with z hz y hy
  apply b.outside
  by_contra! h
  exact b.safe (mem_closedBall.mpr (by linarith [dist_triangle y (b.c z) (b.c 0),b.pos])) hy

lemma constant : ∀ᶠ z in 𝓝 (0:space n), ∀ i, ∀ x ∈ closedBall (point i z) (b.r/2),
    b.val z x = b.val z (point i z) := by
  filter_upwards [b.tips] with z hz i y hy
  have h := mem_closedBall.mp hy
  rcases hz i with hh|hh
  · rw [b.plateau (by rwa [hh] : dist y (b.c z) ≤ b.r/2),
      b.plateau (by rw [hh,dist_self];exact (half_pos b.pos).le)]
  rw [dist_comm] at hh
  rw [b.outside (by linarith [b.pos,dist_triangle (point i z) y (b.c z),dist_comm y (point i z)] :
      b.r ≤ dist y (b.c z)),b.outside (by linarith [b.pos])]

lemma even : ∀ᶠ z in 𝓝 (0:space n), ∀ (i : Fin n) (x : Plane),
    dist x (reflectSide i z x) ≤ b.r → b.val z (reflectSide i z x) = b.val z x := by
  filter_upwards [b.walls] with z hz i y hy
  have he : dist (reflectSide i z y) (reflectSide i z (b.c z)) = dist y (b.c z) :=
    (Shear.Path.mirrorIso z i).dist_eq _ _
  rcases hz i with hh|hh
  · rw [hh] at he
    simp only [val,he]
  have ha : b.r ≤ dist y (b.c z) := by
    linarith [b.pos,dist_triangle (reflectSide i z (b.c z)) (reflectSide i z y) (b.c z),
      dist_comm (reflectSide i z y) (reflectSide i z (b.c z)),
      dist_triangle (reflectSide i z y) y (b.c z),dist_comm y (reflectSide i z y)]
  have hb : b.r ≤ dist (reflectSide i z y) (b.c z) := by
    linarith [b.pos,dist_triangle (reflectSide i z (b.c z)) (reflectSide i z y) (b.c z),
      dist_comm (reflectSide i z y) (reflectSide i z (b.c z)),
      dist_triangle y (reflectSide i z y) (b.c z)]
  rw [b.outside ha,b.outside hb]

end Node

theorem refine_cover (hn : 3 ≤ n) (hR : Regular n R) (hs : A.Smooth)
    (hv : ∀ y ∈ interior (body hn hR 0).pts, ∑ i, (A.m i).f y = 1) :
    ∃ s : Finset (Node A), ∀ᶠ z in 𝓝 (0:space n), ∀ x ∈ (body hn hR z).pts,
      ∃ b ∈ s, b.val z x = 1 := by
  let K := body hn hR 0
  let U := fun b : Node A => ball (b.c 0) (b.r/4)
  have hc : K.pts ⊆ ⋃ b, U b := by
    intro x hx
    obtain ⟨b,rfl⟩ := node_at (nearby hn hR).self_of_nhds hx hs hv
    exact mem_iUnion.mpr ⟨b,mem_ball_self (by have := b.pos;positivity)⟩
  obtain ⟨s,hu⟩ := K.compact.elim_finite_subcover U (fun _ => isOpen_ball) hc
  refine ⟨s,?_⟩
  have ht := contained hn hR (S:=⋃ b ∈ s, U b)
    (isOpen_iUnion fun b => isOpen_iUnion fun _ => (isOpen_ball : IsOpen (U b))) hu
  filter_upwards [ht,(eventually_all_finset s).mpr (fun b _ => b.close)] with z hz he x hx
  obtain ⟨b,hb,hh⟩ := mem_iUnion₂.mp (hz hx)
  exact ⟨b,hb,b.plateau (by
    linarith [mem_ball.mp hh,he b hb,dist_triangle x (b.c 0) (b.c z),dist_comm (b.c 0) (b.c z)])⟩

end Polygon.Transfer.NormalForm.Sectors.FoldPartition

