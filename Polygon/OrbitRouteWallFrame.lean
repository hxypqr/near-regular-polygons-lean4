import Polygon.OrbitRouteWallBranch

/-! # Reflection in either true side of a moving wedge -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real CornerRate Tangential Set OrbitMark Tail.Fan Cone
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n} {x y : Plane}

def side (i : Fin n) (e : Bool) := if e then i+1 else i

def mirror (z : space n) (i : Fin n) (e : Bool) := Shear.Path.mirrorIso z (side i e)

lemma mirror_involutive (z : space n) (i : Fin n) (e : Bool) (x : Plane) :
    mirror z i e (mirror z i e x) = x := Shear.bounce_twice _ _ _

lemma mirror_norm (G : Tail.Fan.NormalData K z) (e : Bool) (x : Plane) :
    ‖centerFrame z i (mirror z i e x)‖ = ‖centerFrame z i x‖ := by
  have he : mirror z i e (point (i+1) z) = point (i+1) z := by
    have hs := (G.ends (side i e))
    change reflectSide (side i e) z _ = _
    have hf : face (theta z (side i e)) (point (i+1) z) =
        face (theta z (side i e)) (point (side i e) z) := by
      cases e
      · exact hs.2.trans hs.1.symm
      rfl
    obtain ⟨h₁,h₂⟩ := reflect_components G (side i e) (point (i+1) z) (point (i+1) z) hf
    simp only [map_sub,sub_self,map_zero,neg_zero,sub_eq_zero] at h₁ h₂
    exact polar_unique _ h₁ h₂
  rw [point_lens,point_lens,←he,IsometryEquiv.dist_eq,he]

lemma mirror_coordinates (G : Tail.Fan.NormalData K z) (e : Bool) (x : Plane) :
    normal (Tail.Fan.delta z i) e (centerFrame z i (mirror z i e x)) =
      -normal (Tail.Fan.delta z i) e (centerFrame z i x) ∧
    along (Tail.Fan.delta z i) e (centerFrame z i (mirror z i e x)) =
      along (Tail.Fan.delta z i) e (centerFrame z i x) := by
  cases e
  · have he := reflect_components G i x (point (i+1) z) ((G.ends i).2.trans (G.ends i).1.symm)
    simp only [normal,along,Bool.false_eq_true,if_false,(base_coords z i _).1,
      (base_coords z i _).2]
    change (-face _ (reflectSide i z x-_)) = _ ∧ (-tangent _ (reflectSide i z x-_)) = _
    rw [he.1,he.2]
    exact ⟨rfl,rfl⟩
  simp only [normal,along,if_true,(aligned_coords G i _).1,(aligned_coords G i _).2]
  exact reflect_components G (i+1) x _ rfl

def coord (z : space n) (i : Fin n) (e : Bool) (x : Plane) :=
  readAngle (Tail.Fan.delta z i) e (centerFrame z i x)

lemma mirror_coord (G : Tail.Fan.NormalData K z) (e : Bool) (x : Plane) :
    coord z i e (mirror z i e x) =
      turnBack (π-Tail.Fan.delta z i) e (coord z i e x) := by
  obtain ⟨h₁,h₂⟩ := mirror_coordinates (i:=i) G e x
  rw [coord,coord,readAngle,readAngle,h₁,h₂,mirror_norm G,neg_div,arctan_neg]
  cases e <;> simp only [baseAngle,turnBack,Bool.false_eq_true,if_false,if_true] <;> ring

def RegularPoint (z : space n) (i : Fin n) (e : Bool) (x : Plane) :=
  centerFrame z i x ≠ 0 ∧ 0 < ‖centerFrame z i x‖+along (Tail.Fan.delta z i) e (centerFrame z i x)

lemma regular_point (G : Tail.Fan.NormalData K z) (e : Bool) (hx : x ∈ K.pts)
    (hn : centerFrame z i x ≠ 0) : RegularPoint z i e x ∧
    coord z i e x = Sector.azimuth (centerFrame z i x) := by
  obtain ⟨ha,he⟩ := closed_reading G i hx hn
  have hb : |Sector.azimuth (centerFrame z i x)-baseAngle (Tail.Fan.delta z i) e| < π := by
    rw [abs_lt]
    cases e <;> simp only [baseAngle,Bool.false_eq_true,if_false,if_true] <;>
      constructor <;> linarith [ha.1,ha.2,(G.gap i).1,pi_pos]
  obtain ⟨hm,hr⟩ := read_point e (norm_pos_iff.mpr hn) he hb
  exact ⟨⟨hn,hm⟩,hr⟩

lemma RegularPoint.reflected {e : Bool} (h : RegularPoint z i e x)
    (G : Tail.Fan.NormalData K z) : RegularPoint z i e (mirror z i e x) := by
  rw [RegularPoint,← norm_pos_iff,mirror_norm G,(mirror_coordinates G _ _).2]
  exact ⟨norm_pos_iff.mpr h.1,h.2⟩

lemma frame_smooth (z : space n) (i : Fin n) : ContDiff ℝ ∞ (centerFrame z i) :=
  (frame (theta z i)).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

lemma RegularPoint.smooth {e : Bool} (h : RegularPoint z i e x) :
    ContDiffAt ℝ ∞ (coord z i e) x :=
  (read_smooth e h.1 h.2).comp x (frame_smooth z i).contDiffAt

end Polygon.Transfer.NormalForm.Sectors.Wall
