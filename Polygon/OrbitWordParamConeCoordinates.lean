import Polygon.OrbitWordParamConeScaledProduct
import Polygon.OrbitWordParamConeInterior

/-! # Wall reversal and moving ray coordinates for signed physical windows -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors

def flipAngle (e : Bool) (u : Angle) : Angle :=
  (u.1,if e then 2*u.1-u.2 else -u.2)

lemma flip_cont (e) : Continuous (flipAngle e) := by
  unfold flipAngle
  split_ifs <;> fun_prop

lemma Legal.flip {u : Angle} (hu : Legal u) (e : Bool) : Legal (flipAngle e u) := by
  refine ⟨hu.positive,?_⟩
  have hp := hu.positive
  cases e
  · have he : B (flipAngle false u) = -B u := by simp [B,flipAngle,neg_div]
    rw [he,cos_neg]
    exact hu.strict
  · have he : B (flipAngle true u) = 2*π-B u := by
      simp only [B,flipAngle,if_true]
      field_simp
    rw [he,cos_two_pi_sub]
    exact hu.strict

lemma flip_signed (a b d : ℝ) (e : Bool) :
    flipAngle e (d,signedAngle (d-a) (d-b) e) = (d,signedAngle a b e) := by
  cases e <;> simp [signedAngle,flipAngle]
  ring

namespace Slab
variable {n m : ℕ} [NeZero n] (D : Circuit n (m+1)) {K : Body} {z : space n}

def coordinates (z : space n) (X : Fin (m+1) → Plane) (i : Fin (m+1)) (e : Bool) : Rays :=
  (flipAngle e (directions D z X i e), (‖source D z X i‖,‖target D z X i‖))

lemma coordinates_eq (H : Tail.Fan.NormalData K z) {X : Fin (m+1) → Plane}
    (hi : Sectors.internal D z X) (i : Fin (m+1)) (e : Bool) :
    physicalRays (turns D z i) (entry D z X i) (exitPoint D z X i) e =
      coordinates D z X i e := by
  let j := wall D i
  have hj : j+1 = (D.legs i).start := sub_add_cancel ..
  have he (x) : centerFrame z j x = frame (Tail.Fan.theta z j) (x - point (D.legs i).start z) := by
    rw [centerFrame,Spectral.Region.polarFrame,hj]
  have hu := (in_sector H j _).mp (hi i).1
  have hv := (in_sector H j _).mp (hi i).2
  rw [he] at hu hv
  have h₁ := ray_angle H j (source D z X i) hu
  have h₂ := ray_angle H j (target D z X i) hv
  have h₃ := opening_eq H j
  rw [hj] at h₁ h₂ h₃
  have he₁ : entry D z X i = frame (Tail.Fan.theta z j) (source D z X i) := he _
  have he₂ : exitPoint D z X i = frame (Tail.Fan.theta z j) (target D z X i) := he _
  rw [physicalRays,he₁,he₂,LinearIsometry.norm_map,LinearIsometry.norm_map]
  unfold coordinates directions
  dsimp only
  rw [h₁,h₂]
  unfold turns
  rw [←h₃]
  exact congrArg (fun u => (u,(‖source D z X i‖,‖target D z X i‖))) (flip_signed _ _ _ e).symm

lemma reference_angles (hn : 5 ≤ n) {s : Arms m} (hs : D.Cuts s) (i : Fin (m+1)) (e : Bool) :
    (coordinates D 0 (atSite D (0,s)) i e).1 = flipAngle e (angles D i e) := by
  have hq : atSite D (0,s) = sites D 0 s 0 := by
    change sites D 0 (shiftCut D 0 s) 0 = _
    rw [shiftCut_zero]
  rw [hq]
  change flipAngle e (sampled D 0 s 0 i e) = _
  rw [sampled_zero D 0 hs,marked_zero hn]

end Slab


end Polygon.Transfer.NormalForm.Cone
