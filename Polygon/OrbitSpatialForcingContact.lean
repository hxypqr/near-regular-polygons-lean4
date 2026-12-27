import Polygon.OrbitSpatialForcingPrefix

/-! # Nearby signed readings in one chart, including the instant of a collision -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}


lemma iso_hit {j : Fin n} (hp : p ∈ edge z j) (w : List (Fin n)) :
    Path.iso z (w++[j]) p = Path.iso z w p := by
  rw [Path.iso_append,show Path.iso z [j] = Path.mirrorIso z j by rw [Path.iso,Path.iso,mul_one]]
  change Path.iso z w (reflectSide j z p) = _
  rw [reflect_fixed hp]

lemma iso_same (h : SameAt z p w l) : Path.iso z w p = Path.iso z l p := by
  rcases h with h|⟨j,hj,h|h⟩
  · rw [h]
  · rw [h,iso_hit hj]
  rw [h,iso_hit hj]

lemma local_position (J : Lift z K x ξ c p v)
    (hw : PhysicalSweep z K p v t w y d) (hl : PhysicalSweep z K p v s l q e)
    (h : SameAt z y w l) :
    dist q y = dist (center x ξ s) (center x ξ t) := by
  have h₁ : center x ξ s = Path.iso z (c++l) q := (J.endpoint hl.sweep).symm
  have h₂ : center x ξ t = Path.iso z (c++w) y := (J.endpoint hw.sweep).symm
  rw [h₁,h₂,iso_same (h.append c),IsometryEquiv.dist_eq]

theorem local_view (H : Arena z K) (J : Lift z K x ξ c p v)
    (hw : PhysicalSweep z K p v t w y d)
    (hl : PhysicalSweep z K p v s l q e)
    {b : List (Fin n)} {y' d' : Plane} (hb : PhysicalSweep z K p v s b y' d')
    (h : SameAt z y w l) (hi : diskChart z K y R i) (hj : diskChart z K y' R j)
    (hr : 0 < r) (hδ : dist (center x ξ s) (center x ξ t) + r ≤ R)
    (hf : ∀ᵐ u ∂volume, f u ≠ 0 → dist u (center x ξ s) < r) :
    view K z (c++b) j f = view K z (c++w) i f := by
  have hR : r ≤ R := le_trans (le_add_of_nonneg_left dist_nonneg) hδ
  rw [view_same H hi (mem_ball_self (hr.trans_le hR)) (h.append c)]
  refine view_match H J hb hl hj hi hr ?_ ?_ hf
  · rwa [dist_self,zero_add]
  rwa [local_position J hw hl h]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
