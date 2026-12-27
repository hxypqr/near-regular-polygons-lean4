import Polygon.OrbitEscapeClockSum

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

namespace Clock
open Construction
variable {L : Beam n} {a b : Beam.Image}

lemma point_inj {α β x r : ℝ} (hr : 0 < r) (ha : |x - α| < π) (hb : |x - β| < π)
    (he : Sector.point α (r^2) = Sector.point β (r^2)) : α = β := by
  have hs := congrArg (fun y : Plane => y 0) he
  have hc := congrArg (fun y : Plane => y 1) he
  simp only [Sector.point,sqrt_sq hr.le,xy_zero,xy_one,neg_inj,mul_right_inj' hr.ne'] at hs hc
  have ht : cos (α-β) = 1 := by
    rw [cos_sub,hs,hc,← sq,← sq,add_comm,sin_sq_add_cos_sq]
  rw [abs_lt] at ha hb
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp ht)

def endpoint (L : Beam n) (a : Beam.Image) :=
  Path.iso 0 (imageWord L.edge a.1 a.2).reverse L.stop

def bearing (w θ : ℝ) (a : Beam.Image) :=
  (if a.1 then -θ else θ) - 2 * a.2 * w

lemma develop (H : Endpoints R L) (ha : a ∈ L.images) :
    let w := π-Tail.Fan.delta 0 L.edge
    let x := centerFrame 0 L.edge L.start
    let y := centerFrame 0 L.edge L.stop
    let α := bearing w (Sector.azimuth y) a
    |Sector.azimuth x - α| < π ∧
      Sector.point α (‖y‖^2) = centerFrame 0 L.edge (endpoint L a) := by
  obtain ⟨hx,_⟩ := closed_reading H.data L.edge H.start H.hs
  obtain ⟨hy,hp⟩ := closed_reading H.data L.edge H.stop H.ht
  have hv := ((mem_iff H.data L a).mp ha).1
  have hd := obtuse_zero H.high L.edge
  let d := if a.1 then a.2 else -a.2
  have hw : imageWord L.edge a.1 d = (imageWord L.edge a.1 a.2).reverse := by
    rcases H.valid_image ha with ⟨he,hj|hj|hj⟩|⟨he,hj|hj⟩ <;> norm_num [d,he,hj,imageWord]
  have hr : visible (readings L.edge L.stop L.start 0 a.1) d := by
    cases he : a.1
    · rw [visible,show angleAt (readings L.edge L.stop L.start 0 false) d =
        -angleAt (rays L a) a.2 by simp [d,he,rays,readings,physicalRays,signedAngle,angleAt];ring,abs_neg]
      exact hv
    · rw [visible,show angleAt (readings L.edge L.stop L.start 0 true) d =
        angleAt (rays L a) a.2 by simp [d,he,rays,readings,physicalRays,signedAngle,angleAt];ring]
      exact hv
  have ht := image_of_data H.data L.edge hd hy hx hp (e:=a.1) (j:=d) hr.le
  rw [hw] at ht
  constructor
  · rw [visible] at hv
    convert hv using 2
    simp only [bearing,rays,readings,angleAt,physicalRays,signedAngle]
    split <;> ring
  · unfold endpoint
    refine Eq.trans ?_ ht
    simp only [virtualSource,bearing,d]
    split <;> simp <;> ring_nf

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
