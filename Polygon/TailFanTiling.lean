import Polygon.TailFanCover
import Polygon.TailFanCrossing
import Polygon.TailTilingForms
import Polygon.TailPieces

/-! # From oriented edge inequalities to the two tilings -/
noncomputable section
namespace Polygon.Tail.Fan
open OrbitMark OrbitFactor Physical Selection Filter Topology Set
variable {n : ℕ} [NeZero n] {R K : Body}

lemma tiled (hn : 3 ≤ n) (p : space n)
    (hk : K.pts = convexHull ℝ (range (displaced p)))
    (ha : ∀ i, 0 < wedge (displaced p i) (displaced p (i+1)))
    (hb : ∀ i j : Fin n, j ≠ i → j ≠ i+1 →
      wedge (displaced p i) (displaced p j) + wedge (displaced p j) (displaced p (i+1)) <
      wedge (displaced p i) (displaced p (i+1)))
    (hc : Pairwise fun i j => Disjoint (interior (moved p i)) (interior (moved p j))) :
    Tiling K (moved p) where
  convex i := convex_convexHull ℝ _
  closed i := by
    apply IsCompact.isClosed
    unfold moved
    apply Set.Finite.isCompact_convexHull
    simp
  cover := by
    rw [hk]
    exact triangle_cover (displaced p) ha hb (crossing _ (centered hn p))
  disjoint := hc

lemma initial (hn : 3 ≤ n) (hR : Regular n R)
    (h : ∀ᶠ p in 𝓝 (0 : space n), Tiling (body hn hR p) (moved p)) :
    Tiling R (cell (n:=n)) := by
  have he : (body hn hR 0).pts = R.pts := by
    rw [(body_actual hn hR).self_of_nhds,hR.2,Orbit.Marking.hull]
    have hz : (marking hn hR).vertices 0 = vertex n := by
      funext i
      rw [Orbit.Marking.vertices,map_zero,add_zero]
    rw [hz]
  have he' : moved (0 : space n) = cell := by funext i; simp [moved,cell]
  have h₀ := h.self_of_nhds
  rw [he'] at h₀
  exact ⟨h₀.convex,h₀.closed,he ▸ h₀.cover,h₀.disjoint⟩

end Polygon.Tail.Fan
