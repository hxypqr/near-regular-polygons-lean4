import Polygon.OrbitHexWaveRegionWindow

/-! Free propagation and one-wall reflection on a ball where the
other support lines cannot be reached by the time window. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real MeasureTheory Filter Set Tail Transfer Tangential
open Tail.Fan OrbitMark OrbitFactor

variable {S Q : Region} {c : Plane} {m : FilterMask} {r δ θ b t : ℝ}

def Local (S Q : Region) (c : Plane) (d : ℝ) : Prop :=
  ∀ x, dist x c < d → (x ∈ S.pts ↔ x ∈ Q.pts)

theorem Local.window (hs : Local S Q c (r+(|t|+δ)))
    (hm : m.InBall c r) (hr : 0 < r) (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h : ℝ) :
    S.window m hD h δ t = Q.window m hD h δ t := by
  obtain ⟨n,hn⟩ := (S.capture c (r+(|t|+δ))).exists
  have he : Q.Near (S.cap n) c (r+(|t|+δ)) := fun x hx =>
    (hn x hx).trans (hs x hx)
  rw [hn.window hm hr hd le_rfl hD h,he.window hm hr hd le_rfl hD h]

def half (θ b : ℝ) : Region where
  pts := {x | face θ x ≤ b}
  closed := isClosed_le (face θ).continuous_of_finiteDimensional continuous_const
  convex := convex_halfSpace_le (face θ).isLinear _
  inside := by
    rw [strict_half]
    exact ⟨ray (b-1) θ, by simp [Tangential.eval]⟩

def imageWindow (θ b : ℝ) (m : FilterMask) {D : Cutoff}
    (hD : Away D) (h δ t : ℝ) : Operators Ambient :=
  ((half θ b).oddPart (reflect θ b)).comp (free.window ((half θ b).trim m) hD h δ t)

theorem Local.images (hs : Local S (half θ b) c (r+(|t|+δ)))
    (hm : m.InBall c r) (hr : 0 < r) (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h : ℝ) :
    S.window m hD h δ t = imageWindow θ b m hD h δ t := by
  rw [hs.window hm hr hd hD h]
  exact window_images (S := half θ b) (strict_half θ b) hm hr hd hD h t

lemma below {d : ℝ} {x : Plane} (hx : dist x c < d) (hc : d ≤ b - face θ c) :
    face θ x ≤ b := by
  have h := Contact.bound (ray 1 θ) (x-c) (ray_norm zero_le_one θ)
  rw [Contact.ray_inner,map_sub] at h
  rw [dist_eq_norm] at hx
  linarith

variable {p : space 6} {K : Body} (N : Tail.Fan.NormalData K p)

def height (K : Body) (p : space 6) (i : Fin 6) (c : Plane) :=
  CornerRate.support K.pts (theta p i) - face (theta p i) c

include N in
lemma side_le (i : Fin 6) (x : Plane) :
    OrientedHull.line (displaced p) i x ≤ 1 ↔
      face (theta p i) x ≤ CornerRate.support K.pts (theta p i) := by
  rw [side_eq N,div_le_one (N.positive i)]

include N in
theorem sector_free (i : Fin 6) (hm : m.InBall c r) (hr : 0 < r) (hd : 0 < δ)
    (h₁ : r+(|t|+δ) ≤ height K p i c) (h₂ : r+(|t|+δ) ≤ height K p (i+1) c)
    {D : Cutoff} (hD : Away D) (h : ℝ) :
    (sector (displaced p) i).window m hD h δ t = free.window m hD h δ t := by
  refine Local.window (fun x hx => ⟨fun _ => mem_univ _,fun _ => ?_⟩) hm hr hd hD h
  exact ⟨(side_le N i x).mpr (below hx h₁),(side_le N _ x).mpr (below hx h₂)⟩

include N in
theorem sector_left (i : Fin 6) (hm : m.InBall c r) (hr : 0 < r) (hd : 0 < δ)
    (h₂ : r+(|t|+δ) ≤ height K p (i+1) c) {D : Cutoff} (hD : Away D) (h : ℝ) :
    (sector (displaced p) i).window m hD h δ t =
      imageWindow (theta p i) (CornerRate.support K.pts (theta p i)) m hD h δ t := by
  refine Local.images (fun x hx => ?_) hm hr hd hD h
  exact ⟨fun u => (side_le N i x).mp u.1,fun u =>
    ⟨(side_le N i x).mpr u,(side_le N _ x).mpr (below hx h₂)⟩⟩

include N in
theorem sector_right (i : Fin 6) (hm : m.InBall c r) (hr : 0 < r) (hd : 0 < δ)
    (h₁ : r+(|t|+δ) ≤ height K p i c) {D : Cutoff} (hD : Away D) (h : ℝ) :
    (sector (displaced p) i).window m hD h δ t =
      imageWindow (theta p (i+1)) (CornerRate.support K.pts (theta p (i+1))) m hD h δ t := by
  refine Local.images (fun x hx => ?_) hm hr hd hD h
  exact ⟨fun u => (side_le N _ x).mp u.2,fun u =>
    ⟨(side_le N i x).mpr (below hx h₁),(side_le N _ x).mpr u⟩⟩

end Polygon.Hexagon.Packet.Spectral.Region
