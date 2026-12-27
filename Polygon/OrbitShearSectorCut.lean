import Polygon.OrbitShearSectorStart
import Polygon.OrbitShearSectorChoose
import Polygon.OrbitCylinderWrapFold

/-! # Unconditional one-period re-cut of every projected physical ray -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark Billiard RegularTiles
variable {n : ℕ} [NeZero n] {K : Body} {v r : ℝ} {j : ℤ} {s : Bool}

lemma start (hn : 5 ≤ n) (hK : Regular n K) (hv : v ∈ Set.Ioo (0:ℝ) π)
    (h : Projected n K (atWall n j s v) r) : Start n j s v r := by
  rcases h with ⟨rfl,h₀|h₀⟩|⟨L,ht,rfl,hb⟩
  · exact start_seam hn hv h₀ (.inl rfl)
  · exact start_seam hn hv h₀ (.inr rfl)
  obtain ⟨k,a,hk,ha⟩ := align hn hb
  obtain ⟨P,F,hF,hp,he,hP⟩ := choose hn hK ht hv hk
  refine ⟨P,F,L.start,atWall n k a,hF,hp,hP,he,?_,fun w hw => span hv hw,ha⟩
  rw [hk]
  exact (launch_info hn hK (.inr ht)).1

theorem positive_cut (hn : 5 ≤ n) (hK : Regular n K) (H : DoubleFold n K) :
    InteriorCut n K := by
  intro j s v r hv h
  obtain ⟨P,F,i,f,hF,hi,hP,he,hv₀,hspan,hpr⟩ := start hn hK hv h
  have hx := hP.positive
  obtain ⟨w,l,hw,hl,h₁,h₂⟩ := polar hx (r*cos v + Twist.c n*(r*sin v))
  refine ⟨w,l,hw,h₁,h₂,?_⟩
  have hs : P.casts (l*sin w) (l*cos w) := by
    rw [h₁,h₂]
    simpa only [Int.cast_one,one_mul] using hP.twist 1
  have hu : |P.first.u| = half n P.first.j P.first.left := P.initial
  obtain ⟨M,hm,ht,ho⟩ := H (P := P) hF hu hi rfl rfl rfl hs.positive hs
  have hd : Window i F (f w) :=
    ⟨forward_speed hn hF hs.positive hl (he w l),f v,hv₀,
      forward_speed hn hF hx h.pos (he v r),hspan w hw⟩
  exact projected hn hK hF hm ht hl hs.positive (he w l) hd (hpr w) ho

end Polygon.Transfer.Shear.Axis.Strips.Sector

namespace Polygon.Transfer.Shear
open Axis.Strips
variable {n : ℕ} [NeZero n] {K : Body}

theorem cutTable (hn : 5 ≤ n) (hK : Regular n K) : CutTable n K :=
  Sector.full_interval hn (Sector.positive_cut hn hK (Wrap.double_fold hn hK))

end Polygon.Transfer.Shear

