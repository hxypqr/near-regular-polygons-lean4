import Polygon.OrbitStageImpact

/-! # Reading a local record from one ordinary impact or a vertex passage

The limits at seams are allowed. The matching velocities at successive
observation points give equality in the triangle inequality. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard CornerRate
variable {p q x y v v' : Plane} {e j : Fin n} {a b d t : ℝ}

def Fit (x y v v' : Plane) :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • v ∧ y = b • v'

def Read (j : Fin n) (x y v v' : Plane) (t : ℝ) :=
  ∃ u, Exact j u x y t ∧ Fit (target j u y - x) (y - source j u x) v v'

lemma straight (G : Tail.Fan.NormalData R (0:space n))
    (hx : x ∈ R.pts) (hy : y ∈ R.pts)
    (hx' : x ≠ point (j+1) 0) (hy' : y ≠ point (j+1) 0) (he : dist x y = t)
    (hf : Fit (y-x) (y-x) v v') : Read j x y v v' t := by
  have h₁ := (closed_reading G j hx (frame_nonzero _ _ hx')).1
  have h₂ := (closed_reading G j hy (frame_nonzero _ _ hy')).1
  refine ⟨1,?_,hf⟩
  rw [Exact,if_neg (by decide : (1:Letter) ≠ 0)]
  refine ⟨?_,(dist_comm y x).trans he⟩
  change |Sector.azimuth (centerFrame 0 j x) - Sector.azimuth (centerFrame 0 j y)
      + 2*(↑(0:ℤ):ℝ)*(π-Tail.Fan.delta (0:space n) j)| ≤ π - Tail.Fan.delta (0:space n) j
  simp only [Int.cast_zero,mul_zero,zero_mul,add_zero,abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

lemma ricochet (h : e = j ∨ e = j+1) (hi : VisibleAt e x y)
    (he : dist (reflectSide e 0 y) x = t)
    (hf : Fit (reflectSide e 0 y-x) (y-reflectSide e 0 x) v v') : Read j x y v v' t := by
  obtain ⟨k,ha,hk,hw⟩ := hi j h
  have hh : imageWord j true k = [e] := by simpa using congrArg List.reverse hw
  obtain ⟨u,hu,hr⟩ : ∃ u : Letter, u ≠ 0 ∧ ray u = ⟨true,k⟩ := by
    rcases ha with rfl|rfl
    · exact ⟨2,by decide,rfl⟩
    exact ⟨3,by decide,rfl⟩
  refine ⟨u,?_⟩
  simp only [Exact,target,source,if_neg hu,hr,hh,List.reverse_singleton]
  exact ⟨⟨hk,he⟩,hf⟩

def Segment (n : ℕ) [NeZero n] (x y v v' : Plane) (t : ℝ) :=
  (dist x y = t ∧ Fit (y-x) (y-x) v v') ∨
    (∃ (p : Plane) (e : Fin n), p ∈ edge 0 e ∧ dist p y ≤ t ∧
      VisibleAt e x y ∧ dist (reflectSide e 0 y) x = t ∧
        Fit (reflectSide e 0 y-x) (y-reflectSide e 0 x) v v') ∨
    ∃ j : Fin n, dist (tip j) y < t ∧ dist x (tip j) + dist y (tip j) = t ∧
      Fit (tip j - x) (y - tip j) v v'

lemma read_segment {i : Fin (S.degree+1)} (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hs : Y.ShortPair Z η) (hη : η ≤ P.radius) (hy : y ∈ Y.A.supports (w i))
    (hx' : x ∈ interior R.pts) (hy' : y ∈ interior R.pts)
    (ha : Segment n x y v v' (elapsed P S i)) :
    Read (Y.A.edge (w i)) x y v v' (elapsed P S i) := by
  rcases ha with ⟨he,hf⟩|⟨p,e,hp,hpy,hi,he,hf⟩|⟨j,hpy,he,hf⟩
  · have G := (normal_data hn hR).self_of_nhds
    rw [regular_zero _ hR] at G
    have h := regular hn hR
    exact straight G (interior_subset hx') (interior_subset hy')
      (fun he => (h.vertex_frontier _).2 (he ▸ hx'))
      (fun he => (h.vertex_frontier _).2 (he ▸ hy')) he hf
  · exact ricochet (chart_side hz hs hη hp hy hpy) hi he hf
  have heq := chart_vertex hz hs hη hy hpy
  subst j
  exact ⟨0,by rw [Exact,if_pos rfl];exact he,hf⟩

lemma aligned {x y z v : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : x-y = a • v) (h₂ : z-x = b • v) : dist y z = dist x y + dist x z := by
  rw [dist_comm y,dist_comm x z,dist_eq_norm,dist_eq_norm,dist_eq_norm,
    ←sub_add_sub_cancel z x y,h₁,h₂,←add_smul,norm_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg (add_nonneg hb ha),Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  ring

end Stage
end Polygon.Transfer.NormalForm.Sectors
