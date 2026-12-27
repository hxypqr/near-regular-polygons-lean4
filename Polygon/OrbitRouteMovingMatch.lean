import Polygon.OrbitRouteMovingUnique
import Polygon.OrbitRouteLiftedPhases

/-! # Exact matching of the signed wave at a change of charts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {x y p v u u' a b ξ : Plane}
    {c w w' : List (Fin n)} {t l r d : ℝ} {i j : Option (Fin n)} {f : Ambient}

theorem view_same (H : Arena z K) (hi : diskChart z K a l i)
    (hx : x ∈ ball a l) (hw : SameAt z x w w') (f : Ambient) :
    view K z w i f = view K z w' i f := by
  rcases hw with h|⟨e,he,h|h⟩
  · rw [h]
  · rw [h,view_flip H hi he hx]
  rw [h,view_flip H hi he hx]

theorem view_match (H : Arena z K) (J : Lift z K p ξ c v u)
    (hw : PhysicalSweep z K v u t w x u')
    {u'' : Plane} (hw' : PhysicalSweep z K v u t w' y u'')
    (hi : diskChart z K a l i) (hj : diskChart z K b r j)
    (hd : 0 < d) (hx : dist x a + d ≤ l) (hy : dist y b + d ≤ r)
    (hf : ∀ᵐ q ∂volume, f q ≠ 0 → dist q (center p ξ t) < d) :
    view K z (c++w) i f = view K z (c++w') j f := by
  obtain ⟨rfl,hh⟩ := hw.unique_position H hw'
  have h₁ : x ∈ ball a l := mem_ball.mpr (by linarith)
  have h₂ : x ∈ ball b r := mem_ball.mpr (by linarith)
  rw [view_same H hi h₁ (hh.append c)]
  apply view_overlap H hi hj hw.ends h₁ h₂
  filter_upwards [(Region.preserving (Path.iso z (c++w'))).quasiMeasurePreserving.ae hf]
    with q hq hne
  have he := hq hne
  have hv : center p ξ t = Path.iso z (c++w') x := (J.endpoint hw'.sweep).symm
  rw [hv,IsometryEquiv.dist_eq] at he
  exact ⟨mem_ball.mpr (by linarith [dist_triangle q x a]),
    mem_ball.mpr (by linarith [dist_triangle q x b])⟩

theorem view_match_of_support (H : Arena z K) (J : Lift z K p ξ c v u)
    (hw : PhysicalSweep z K v u t w x u')
    {u'' : Plane} (hw' : PhysicalSweep z K v u t w' y u'')
    (hi : diskChart z K a l i) (hj : diskChart z K b r j)
    (hd : 0 < d) (hx : dist x a + d ≤ l) (hy : dist y b + d ≤ r)
    {φ : Plane → ℂ} (hf : ⇑f =ᵐ[volume] φ) (hs : Function.support φ ⊆ ball (center p ξ t) d) :
    view K z (c++w) i f = view K z (c++w') j f := by
  apply view_match H J hw hw' hi hj hd hx hy
  filter_upwards [hf] with q hq hne
  exact mem_ball.mp (hs (show φ q ≠ 0 from hq ▸ hne))

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

