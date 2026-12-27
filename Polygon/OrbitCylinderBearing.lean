import Polygon.OrbitCylinderTemplates

/-! # Coordinates of a straight chain measured in the outgoing edge frame -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real OrbitMark
variable {n : ℕ} [NeZero n]

def bearing (p : Leg n) := InnerProductGeometry.angle (side p.start) (outgoing p)
def dx (t l : ℝ) := -l*sin t
def dy (t l : ℝ) := l*cos t

lemma norm_components (t l : ℝ) : dx t l ^ 2 + dy t l ^ 2 = l^2 := by
  rw [dx,dy,mul_pow,mul_pow,neg_sq,← mul_add,sin_sq_add_cos_sq,mul_one]

omit [NeZero n] in
lemma rotate_components (j : ℕ) (t l : ℝ) :
    rotX n j (dx t l) (dy t l) = dx (t+j*(π/n)) l ∧
    rotY n j (dx t l) (dy t l) = dy (t+j*(π/n)) l := by
  unfold dx dy rotX rotY
  rw [sin_add,cos_add]
  constructor <;> ring

namespace Atlas
variable (D : Atlas n)

/-- A displacement in the edge frame of the initial vertex. -/
def along (t l : ℝ) := D.has (dx t l) (dy t l)

def available (p : Piece n) :=
  D.along (bearing p.start) p.len ∧
    (p.rest ≠ [] → D.along (bearing p.start) (p.start.length 0) ∧
      D.along (bearing p.start) (p.len - p.start.length 0))

lemma break_at_first {p : Piece n} (hp : D.available p) (hr : p.rest ≠ []) :
    Splits D (dx (bearing p.start) p.len) (dy (bearing p.start) p.len) := by
  have ha : 0 < p.start.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr p.start.nonzero)
  have hb : p.start.length 0 < p.len := by
    unfold Piece.len total
    rw [lt_add_iff_pos_right]
    cases h : p.rest with
    | nil => contradiction
    | cons l u =>
      rw [List.map_cons,List.sum_cons]
      refine add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr l.nonzero)) ?_
      exact List.sum_nonneg (fun a h => by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
        exact norm_nonneg _)
  have hc := ha.trans hb
  refine ⟨p.start.length 0/p.len,div_pos ha hc,(div_lt_one hc).2 hb,?_,?_⟩
  · have h := (hp.2 hr).1
    unfold along at h
    convert h using 1 <;> simp only [dx,dy] <;> field_simp
  · have h := (hp.2 hr).2
    unfold along at h
    convert h using 1 <;> simp only [dx,dy] <;> field_simp

def edgePictures : Pictures D D.available where
  x p := dx (bearing p.start) p.len
  y p := dy (bearing p.start) p.len
  member _ h := h.1
  metric _ _ := norm_components _ _
  cut _ h := D.break_at_first h

theorem single (q : Leg n) :
    D.available (Piece.single q) ↔ D.along (bearing q) (q.length 0) := by
  simp [available,Piece.single,Piece.len,total]

end Atlas
end Polygon.Transfer.Shear.Axis

