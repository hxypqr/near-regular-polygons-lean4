import Polygon.OrbitShearRayFlights

/-! Two strict determinant signs decide whether the line crosses
a given open side outwards. No intersection times are part of
the criterion. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark Transfer.Ray
local notation "det" => Polygon.Selection.wedge
variable {n : ℕ} [NeZero n] {x : space n} {K : Body}

def signs (x : space n) (p v : Plane) (i : Fin n) :=
  det v (point i x - p) < 0 ∧ 0 < det v (point (i+1) x - p)

lemma mix (p v A B : Plane) {a b : ℝ} (h : a+b = 1) :
    det v (a • A + b • B - p) = a*det v (A-p)+b*det v (B-p) := by
  rw [show a • A + b • B - p = a • (A-p)+b • (B-p) by
    rw [show a = 1-b by linarith];module]
  simp [Polygon.Selection.wedge]
  ring

lemma orientation (x : space n) (p v : Plane) (i : Fin n) :
    face x i v = (det v (point (i+1) x-p) - det v (point i x-p)) /
      det (point i x) (point (i+1) x) := by
  change (det (point i x) v + det v (point (i+1) x)) / _ = _
  congr 1
  simp [Polygon.Selection.wedge]
  ring

theorem criterion (H : Arena x K) (p v : Plane) (i : Fin n) :
    Cut x p v i ↔ signs x p v i := by
  have hpos : 0 < det (point i x) (point (i+1) x) := H.oriented.orientation i
  let A := point i x
  let B := point (i+1) x
  let s := det v (A-p)
  let t := det v (B-p)
  have hh : 0 < face x i v ↔ s < t := by
    rw [orientation x p,lt_div_iff₀ hpos,zero_mul,sub_pos]
  constructor
  · rintro ⟨hf,r,a,b,ha,hb,he,he'⟩
    have hu := hh.mp hf
    have hz : a*s+b*t = 0 := by
      rw [show a*s+b*t = _ from (mix p v A B he).symm]
      change a • A+b • B = _ at he'
      rw [he',line,add_sub_cancel_left]
      simp [Polygon.Selection.wedge]
      ring
    change s < 0 ∧ 0 < t
    constructor
    · nlinarith only [congrArg (fun z => z*s) he,hz,mul_pos hb (sub_pos.mpr hu)]
    · nlinarith only [congrArg (fun z => z*t) he,hz,mul_pos ha (sub_pos.mpr hu)]
  · rintro ⟨hs,ht⟩
    change s < 0 at hs
    change 0 < t at ht
    have hd := sub_pos.mpr (hs.trans ht)
    let a := t/(t-s)
    let b := -s/(t-s)
    have ha : 0 < a := div_pos ht hd
    have hb : 0 < b := div_pos (neg_pos.mpr hs) hd
    have he : a+b = 1 := by
      rw [show a+b=(t-s)/(t-s) by unfold a b;rw [← add_div,sub_eq_add_neg]]
      exact div_self hd.ne'
    let q := a • A+b • B
    have hz : det v (q-p) = 0 := by
      rw [mix p v A B he]
      change a*s+b*t = 0
      unfold a b
      ring
    have hv : det v (A-p) ≠ 0 := hs.ne
    have hq := Polygon.Selection.cramer hv (q-p)
    rw [hz,zero_div,zero_smul,add_zero] at hq
    refine ⟨hh.mpr (hs.trans ht),det (q-p) (A-p) / det v (A-p),a,b,ha,hb,he,?_⟩
    change q = p + (det (q-p) (A-p) / det v (A-p)) • v
    rw [hq];abel

end Polygon.Transfer.Shear.Billiard
