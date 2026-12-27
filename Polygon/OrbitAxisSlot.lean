import Polygon.OrbitAxisArm
import Polygon.OrbitRoutePrompt

/-! # Evaluation of the physical angular front on a translated axis

The directions, signs and direct distances are evaluated in the
physical charts. Translation may be different at each sample as long
as the gaps remain positive. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


private lemma shift_angle (i : Fin n) (y : Plane) (hy : y ≠ point (i+1) 0)
    (t : ℝ) (ht : 0 < dist y (point (i+1) 0) + t) :
    Sector.azimuth (centerFrame 0 i (y + t • unitDir (y-point (i+1) 0))) =
      Sector.azimuth (centerFrame 0 i y) := by
  let q := point (i+1) (0:space n)
  have hd : 0 < dist y q := dist_pos.mpr hy
  have he : y+t • unitDir (y-q)-q = ((dist y q + t)/dist y q) • (y-q) := by
    rw [add_div,div_self hd.ne',add_smul,one_smul,div_eq_mul_inv,mul_smul,dist_eq_norm,
      unitDir]
    abel
  unfold centerFrame Region.polarFrame
  rw [he,map_smul]
  exact Sector.azimuth_scale (div_pos ht hd) _

lemma Located.tip_value (H : G.Located R) (hu : G.Spaced u)
    {i : Fin (k+1)} (hi : i ∈ G.cuts) :
    tipCoefficient (e i) (G.leaveAt u (previous i)) (G.arriveAt u i) 0 =
      angular e X i / √(beforeGap e X u i * afterGap e X u i) := by
  have hp : previous i+1 = i := by rw [previous_sub,sub_add_cancel]
  obtain ⟨ha,hb⟩ := (hu i).1 hi
  let q := point (e i+1) (0:space n)
  have he : unitDir (q - X (previous i)) = -unitDir (X (previous i) - q) := by
    rw [unitDir,← neg_sub (X (previous i)),norm_neg,smul_neg]
    rfl
  have hx := shift_angle (e i) (X (previous i)) (H.off _ _) (-u (previous i))
    (show 0 < dist (X (previous i)) q + -u (previous i) from ha)
  have hy := shift_angle (e i) (X i) (H.off _ _) (u i) hb
  have hd := radial_leave (X (previous i)) q (H.off _ _) (u (previous i)) ha.le
  have hf := radial_enter (X i) q (H.off _ _) (u i) hb.le
  simp only [tipCoefficient,leaveAt,arriveAt,leaving,entering,after,before,hp,if_pos hi,
    readings,physicalRays,tip]
  rw [hd,hf,he,smul_neg,← neg_smul,hx,hy]
  rfl

def physicalFront (G : CornerPlan e T X) (ρ : ℝ) (i : Fin (k+1)) (x y : Plane) : ℂ :=
  if i ∈ G.cuts then ↑(tipCoefficient (e i) x y 0)
  else Beam.sign (G.image i) * outgoingFactor ρ *
    ↑((√(trail (e i) 0 x y (G.image i).1 (G.image i).2))⁻¹)

theorem Located.front_value (H : G.Located R) (hu : G.Spaced u) (ρ : ℝ) (i : Fin (k+1)) :
    G.physicalFront ρ i (G.leaveAt u (previous i)) (G.arriveAt u i) =
      G.localFront u ρ G.factors i := by
  by_cases hi : i ∈ G.cuts
  · rw [physicalFront,if_pos hi,H.tip_value hu hi,localFront,if_pos hi,angle_value G hi]
  have hd := H.direct_time i hi
  have hp : previous i+1 = i := by rw [previous_sub,sub_add_cancel]
  have hx := H.ne_after (previous i)
  rw [after,hp,if_neg hi] at hx
  have he : trail (e i) 0 (G.leaveAt u (previous i)) (G.arriveAt u i)
      (G.image i).1 (G.image i).2 = straightGap T u i := by
    rw [leaveAt,arriveAt,leaving,entering,after,before,hp,if_neg hi,if_neg hi,straightGap,←hd]
    exact direct_shift 0 _ _ _ hx _ _ (by rw [hd]; exact ((hu i).2 hi).le)
  rw [physicalFront,if_neg hi,he,localFront,if_neg hi,div_eq_mul_inv,
    Complex.ofReal_mul,direct_sign G hi]
  ring

theorem Located.front_product (H : G.Located R) (hv : ¬G.Varies R)
    (hx : ∀ i, X i ∈ interior R.pts) (hu : G.Spaced u) (ρ : ℝ) :
    (∏ i, G.physicalFront ρ i (G.arriveAt u (previous i)) (G.arriveAt u i)) =
      ∏ i, G.localFront u ρ G.factors i := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [←H.front_value hu]
  have he : G.arriveAt u (previous i) = G.leaveAt u (previous i) := by
    rw [arriveAt,leaveAt,H.align hv (hx _)]
  rw [he]

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
