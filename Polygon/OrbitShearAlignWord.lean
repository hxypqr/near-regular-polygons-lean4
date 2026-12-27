import Polygon.OrbitShearAlignChord
import Polygon.OrbitEdgeWordPolynomial

/-! # Change of endpoints and frame for the developed closing word

Use the affine map with linear part the negative of the reflection that
takes the old endpoints to 2,0. Its translation is the sum of the new
endpoints. Thus it sends the old endpoints to 0,2 in that order. -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

def chordLinear (j : Fin n) : Plane →ₗ[ℝ] Plane :=
  -(ortho (closingCopy j)).toLinearEquiv.toLinearMap

lemma chordLinear_apply (j : Fin n) (v : Plane) : chordLinear j v = -ortho (closingCopy j) v := rfl

lemma chordLinear_inner (j : Fin n) (u v : Plane) :
    inner ℝ (chordLinear j u) (chordLinear j v) = inner ℝ u v := by
  rw [chordLinear_apply,chordLinear_apply,inner_neg_left,inner_neg_right,neg_neg,
    LinearIsometryEquiv.inner_map_map]

lemma chordLinear_J (j : Fin n) (v : Plane) : chordLinear j (J v) = -J (chordLinear j v) := by
  simp [chordLinear_apply,closingCopy,ortho,shift_J,reflection_J]

def chordOrigin (n : ℕ) [NeZero n] := vertex n 0 + vertex n (1+1)

def normalizeStep (j : Fin n) (A : Closing.Segment ↥(space n)) : Closing.Segment ↥(space n) :=
  let S := action n (closingCopy j)⁻¹
  let a := A.α.comp S
  ⟨chordLinear j A.v,-a, (chordLinear j).comp (A.w.comp S) + a.smulRight (J (chordOrigin n))⟩

lemma normalize_v (j : Fin n) (A : Closing.Segment ↥(space n)) :
    (normalizeStep j A).v = chordLinear j A.v := rfl

lemma normalize_α (j : Fin n) (A : Closing.Segment ↥(space n)) (x : space n) :
    (normalizeStep j A).α x = -A.α (action n (closingCopy j)⁻¹ x) := rfl

lemma normalize_w (j : Fin n) (A : Closing.Segment ↥(space n)) (x : space n) :
    (normalizeStep j A).w x =
      chordLinear j (A.w (action n (closingCopy j)⁻¹ x)) +
        A.α (action n (closingCopy j)⁻¹ x) • J (chordOrigin n) := rfl

lemma normalize_one (j : Fin n) : normalizeStep j 1 = 1 := by
  refine Closing.Segment.ext ?_ (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · exact map_zero _
  · exact neg_zero
  · change chordLinear j 0 + (0:ℝ) • J (chordOrigin n) = 0
    simp

lemma normalize_mul (j : Fin n) (A B : Closing.Segment ↥(space n)) :
    normalizeStep j (A*B) = normalizeStep j A * normalizeStep j B := by
  refine Closing.Segment.ext ?_ (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · exact map_add _ _ _
  · simp only [normalize_α,Closing.Segment.mul_α]; ring
  · simp only [normalize_w,normalize_α,normalize_v,Closing.Segment.mul_w,
      Closing.Segment.mul_α,map_add,map_smul,chordLinear_J]
    module

lemma normalize_power (j : Fin n) (A : Closing.Segment ↥(space n)) (s : ℝ) :
    normalizeStep j (A.power s) = (normalizeStep j A).power s := by
  refine Closing.Segment.ext ?_ (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · simp only [normalize_v,Closing.Segment.power_v,map_smul]
  · simp only [normalize_α,Closing.Segment.power_α]; ring
  · simp only [normalize_w,normalize_α,normalize_v,Closing.Segment.power_w,
      Closing.Segment.power_α,map_add,map_smul,chordLinear_J]
    module

def normalizeWord (j : Fin n) : Word ↥(space n) → Word ↥(space n)
  | .fixed A => .fixed (normalizeStep j A)
  | .join W U => .join (normalizeWord j W) (normalizeWord j U)
  | .loops k W => .loops k (normalizeWord j W)

theorem normalize_eval (j : Fin n) (W : Word ↥(space n)) (z : ℝ × ℝ) :
    (normalizeWord j W).eval z = normalizeStep j (W.eval z) := by
  induction W with
  | fixed => rfl
  | join W U hw hu => rw [normalizeWord,Word.eval,Word.eval,hw,hu,normalize_mul]
  | loops k W hw => rw [normalizeWord,Word.eval,Word.eval,hw,normalize_power]

theorem normalize_wind (j : Fin n) {W : Word ↥(space n)} (h : W.wind (0,0) = 1) :
    (normalizeWord j W).wind (0,0) = 1 := by
  rw [← Word.eval_wind,normalize_eval,Word.eval_wind,h,normalize_one]

end Polygon.Transfer.Shear.Order

