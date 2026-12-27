import Polygon.OrbitShearAlignWord
import Polygon.OrbitEdgeInteger

/-! # Invariance of the chord numerator in the normalized frame -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n] {A : Piece n → Prop}

lemma closing_vertices (j : Fin n) :
    perm (closingCopy j) j = 1+1 ∧ perm (closingCopy j) (stop true j) = 0 := by
  constructor <;> apply (ZMod.finEquiv n).injective
  · rw [(closingCopy_ends j).1,map_add,map_one]
    ring
  · rw [(closingCopy_ends j).2,map_zero]

lemma closing_vector (j : Fin n) :
    chordLinear j (vertex n (stop true j) - vertex n j) = chordVector n := by
  rw [chordLinear_apply,map_sub,ortho_vertex,ortho_vertex,
    (closing_vertices j).1,(closing_vertices j).2,chordVector,side,side,zero_add]
  abel

lemma closing_delta (j : Fin n) (x : space n) :
    chordLinear j ((read (stop true j) - read j).toLinearMap (action n (closingCopy j)⁻¹ x)) =
      (chordDelta n).toLinearMap x := by
  let g := closingCopy j
  have h : action n g (action n g⁻¹ x) = x := by
    change (action n g * action n g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have e (i) : ortho g ((action n g⁻¹ x).val i) = x.val (perm g i) := by
    rw [← act_apply g (action n g⁻¹ x) i]
    exact congrArg (fun y : space n => y.val (perm g i)) h
  change -ortho g ((action n g⁻¹ x).val (stop true j) - (action n g⁻¹ x).val j) =
    delta (0:Fin n) x + delta 1 x
  rw [map_sub,e,e,delta_apply,delta_apply,zero_add]
  dsimp only [g]
  rw [(closing_vertices j).1,(closing_vertices j).2]
  abel

theorem normalize_numerator (L : Label n A) (hc : L.chord = true) (a b : ℝ) (x : space n) :
    ((normalizeWord L.j L.word).eval (a,b)).numerator (chordVector n)
      (vertex n (1+1)) (chordDelta n).toLinearMap x =
    L.numerator (a,b) (action n (closingCopy L.j)⁻¹ x) := by
  rw [normalize_eval,Label.numerator,hc,Closing.Segment.numerator_apply,
    Closing.Segment.numerator_apply,← chordLinear_inner L.j (vertex n _ - vertex n _ + _) _,
    map_add,closing_vector,normalize_v,map_add,map_add,closing_delta,map_smul,chordLinear_J,
    normalize_α,normalize_w,chordOrigin,chordLinear_apply _ (vertex n _),
    ortho_vertex,(closing_vertices L.j).2]
  congr 1
  rw [map_add,map_neg]
  module

end Polygon.Transfer.Shear.Order

