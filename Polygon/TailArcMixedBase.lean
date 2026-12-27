import Polygon.CornerRateIrregular
import Polygon.CornerRateTranslate

/-! The signed width operator for a finite cyclic system of normals.
Adjacent support intersections give a polygonal circuit, with the
specified normal at each edge. -/

noncomputable section
namespace Polygon.CornerRate.Cyclic
open Set Real Tangential

variable {n : ℕ} {θ δ : Fin n → ℝ} (F : Cyclic θ δ)

def offsetLeft (h : Fin n → ℝ) (i : Fin n) :=
  (h (F.next.symm i) - h i * cos (δ (F.next.symm i))) / sin (δ (F.next.symm i))

def offsetRight (h : Fin n → ℝ) (i : Fin n) :=
  (h (F.next i) - h i * cos (δ i)) / sin (δ i)

def edgeLength (h : Fin n → ℝ) (i : Fin n) := F.offsetLeft h i + F.offsetRight h i

def sideVertex (h : Fin n → ℝ) (i : Fin n) : Plane :=
  (coords_exists (θ i) (h i) (F.offsetRight h i)).choose

lemma vertex_face (h : Fin n → ℝ) (i : Fin n) : face (θ i) (F.sideVertex h i) = h i :=
  (coords_exists (θ i) (h i) (F.offsetRight h i)).choose_spec.1

lemma vertex_tangent (h : Fin n → ℝ) (i : Fin n) :
    tangent (θ i) (F.sideVertex h i) = F.offsetRight h i :=
  (coords_exists (θ i) (h i) (F.offsetRight h i)).choose_spec.2

include F in
lemma gap_sin_pos (i : Fin n) : 0 < sin (δ i) :=
  sin_pos_of_pos_of_lt_pi (F.gap i).1 (F.gap i).2

lemma vertex_next (h : Fin n → ℝ) (i : Fin n) :
    face (θ (F.next i)) (F.sideVertex h i) = h (F.next i) := by
  rw [← F.forward, turn_right, F.vertex_tangent, F.vertex_face, offsetRight,
    div_mul_cancel₀ _ (F.gap_sin_pos i).ne', sub_add_cancel]

lemma vertex_prev (h : Fin n → ℝ) (i : Fin n) :
    face (θ i) (F.sideVertex h (F.next.symm i)) = h i := by
  simpa using F.vertex_next h (F.next.symm i)

lemma vertex_prev_tangent (h : Fin n → ℝ) (i : Fin n) :
    tangent (θ i) (F.sideVertex h (F.next.symm i)) = -F.offsetLeft h i := by
  have he := F.vertex_face h (F.next.symm i)
  rw [← F.backward, turn_left, F.vertex_prev] at he
  rw [offsetLeft, ← neg_div, eq_div_iff (F.gap_sin_pos _).ne']
  linarith only [he]

lemma edge_step (h : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    face (θ i + a) (F.sideVertex h i) =
      face (θ i + a) (F.sideVertex h (F.next.symm i)) + F.edgeLength h i * sin a := by
  rw [turn_right, turn_right, F.vertex_face, F.vertex_prev, F.vertex_tangent,
    F.vertex_prev_tangent, edgeLength]
  ring

lemma edge_advance (h : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    face (θ i + a) (F.sideVertex h (F.next i)) =
      face (θ i + a) (F.sideVertex h i) + F.edgeLength h (F.next i) * sin (a - δ i) := by
  have he : face (θ i + a) = face (θ (F.next i) + (a - δ i)) := by
    rcases F.adjacent i with ha|ha
    · rw [show θ i + a = θ (F.next i) + (a - δ i) by linarith]
    rw [show θ i + a = θ (F.next i) + (a - δ i) + 2*π by linarith, face_periodic]
  rw [he, F.edge_step h (F.next i), Equiv.symm_apply_apply]

lemma edge_support (H : Set Plane) (i : Fin n) :
    F.edgeLength (fun j => support H (θ j)) i = F.left H i + right θ δ H i := by
  rw [edgeLength, offsetLeft, offsetRight, left, right, edgeOffset, edgeOffset,
    F.ahead, F.behind]

lemma edge_sub (h g : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    F.edgeLength (fun j => h j - b * g j) i = F.edgeLength h i - b * F.edgeLength g i := by
  unfold edgeLength offsetLeft offsetRight
  ring

lemma edge_plane (q : Plane) (i : Fin n) :
    F.edgeLength (fun j => face (θ j) q) i = 0 := by
  rw [edgeLength, offsetLeft, offsetRight, ← F.backward, ← F.forward, turn_left, turn_right,
    add_sub_cancel_right, add_sub_cancel_right, mul_div_cancel_right₀ _ (F.gap_sin_pos _).ne',
    mul_div_cancel_right₀ _ (F.gap_sin_pos _).ne', neg_add_cancel]

end Polygon.CornerRate.Cyclic
