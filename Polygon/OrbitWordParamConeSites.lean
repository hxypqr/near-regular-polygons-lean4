import Polygon.OrbitWordParamConeDevelop

/-! # Two-sided sampling of the cone jumps at the same moving spatial points -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n] (D : Circuit n (m+1)) (z : space n)

/-- The integration variable of each leg is a point in its initial developed chart. -/
def sites (s : Arms m) (x : V m) (i : Fin (m+1)) : Plane :=
  samplingPoint (D.legs i) z (cuts s x i) (heights x i)

def source (X : Fin (m+1) → Plane) (i : Fin (m+1)) : Plane :=
  unfoldPoint z (D.legs (i-1)).word.reverse (X (i-1)) - point (D.legs i).start z

def target (X : Fin (m+1) → Plane) (i : Fin (m+1)) : Plane :=
  X i - point (D.legs i).start z

def directions (X : Fin (m+1) → Plane) : Field m := fun i e =>
  let u := movedSide (D.legs i).start z
  let α := InnerProductGeometry.angle u (source D z X i)
  let β := InnerProductGeometry.angle u (target D z X i)
  (opening (D.legs i).start z, if e then α + β else α - β)

def sampled (s : Arms m) (x : V m) := directions D z (sites D z s x)

theorem source_eq (s : Arms m) (x : V m) (i : Fin (m+1)) :
    source D z (sites D z s x) i =
      reverseOffset (D.legs (i-1)) z (cuts s x (i-1)) (heights x (i-1)) := by
  rw [source,sites,reverseOffset,D.joins]

theorem target_eq (s : Arms m) (x : V m) (i : Fin (m+1)) :
    target D z (sites D z s x) i =
      sampleOffset (departRay (D.legs i) z) (cuts s x i) (heights x i) := by
  rw [target,sites,samplingPoint,add_sub_cancel_left]

variable {s : Arms m}
theorem sampled_zero (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (lengths D z i)) :
    sampled D z s 0 = marked D z := by
  funext i e
  have hl (j) : 0 < (D.legs j).length z := (hs j).1.trans (hs j).2
  have ha : 0 < 1 - s (i-1)/(D.legs (i-1)).length z :=
    sub_pos.mpr ((div_lt_one (hl _)).mpr (hs _).2)
  have hb : 0 < s i / ‖departRay (D.legs i) z‖ := div_pos (hs i).1 (hl i)
  simp only [sampled,directions,source_eq,target_eq,cuts_zero,heights_zero,Pi.zero_apply,
    reverseOffset_axis,sampleOffset,zero_div,zero_smul,add_zero,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ha,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hb,marked,incident,departing]

/-- The density on actual developed sites. Source and target vectors use the
same marked vertex, but each site is unfolded into two adjacent leg charts. -/
def sitePulse (G : Gates m) (T : Arms m) (h : ℝ) (f : Arms m) (X : Fin (m+1) → Plane)
    (i : Fin (m+1)) (e : Bool) : ℂ :=
  let u := ‖target D z X i‖
  let v := ‖source D z X i‖
  ((↑(2*π*h):ℂ)⁻¹ * phase ((f i/h)*(v + u - T i))) *
    ((√(u*v))⁻¹ • (G i e).moving (directions D z X i e) u v h (f i))

theorem sitePulse_eq (G : Gates m) (T s : Arms m) (h p : ℝ) (x : V m)
    (hl : ∀ i, 0 < lengths D z i) :
    sitePulse D z G T h (frequency p x) (sites D z s x) =
      movingPulse G (sampled D z s) (lengths D z) T s h p x := by
  funext i e
  have he : ‖source D z (sites D z s x) i‖ = leftRadius (lengths D z) s x i := by
    rw [source_eq,reverseOffset_norm (l:=D.legs (i-1)) (x:=z) (hl _)]
    rfl
  have he' : ‖target D z (sites D z s x) i‖ = rightRadius s x i := by
    rw [target_eq,norm_sampleOffset (v:=departRay (D.legs i) z) (hl i)]
    rfl
  simp only [sitePulse,he,he']
  rfl

def siteIntegral (G : Gates m) {T s : Arms m} {p : ℝ}
    (H : Chart (lengths D z) T s p) (taper : V m → ℂ) (h : ℝ) :=
  ∫ x in H.g '' H.U, taper x * mix D (sitePulse D z G T h (frequency p x) (sites D z s x))

theorem siteIntegral_eq (G : Gates m) {T s : Arms m} {p : ℝ}
    (H : Chart (lengths D z) T s p) (taper : V m → ℂ) (h : ℝ)
    (hl : ∀ i, 0 < lengths D z i) :
    siteIntegral D z G H taper h = movingIntegral D G (sampled D z s) H taper h := by
  unfold siteIntegral movingIntegral
  simp_rw [fun x => sitePulse_eq D z G T s h p x hl]


end Cone

end Polygon.Transfer.NormalForm
