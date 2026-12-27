import Polygon.OrbitCylinderWind
import Polygon.OrbitShearCoreBand
import Polygon.OrbitInnerFamily

/-! # A common nested word for all inner twists of each arm -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open OrbitMark OrbitMark.Closing
variable {n m : ℕ} [NeZero n] {A : Piece n → Prop} {D : Axis.Atlas n}

def rowWord (h₅ : 5 ≤ n) (c : Bool) (i : Fin n) : Word ↥(space n) :=
  if c then loops h₅ true i else (printed_winding h₅ i).choose

lemma row_literal (h₅ : 5 ≤ n) (c : Bool) (i : Fin n) :
    Path.literal (decoder n) (rowWord h₅ c i) := by
  cases c
  · exact (printed_winding h₅ i).choose_spec.1
  · exact readable h₅ true i

lemma row_wind (h₅ : 5 ≤ n) (c : Bool) (i : Fin n) :
    Wind c i (rowWord h₅ c i) := by
  cases c
  · exact (printed_winding h₅ i).choose_spec.2.1
  · exact balanced h₅ true i

namespace Layout
variable (T : Layout n m) (P : Axis.Pictures D A) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hr : D.Reflects)

def rowLabels (i : Fin m) : Label n A :=
  Path.label P h₅ h₆ hr (T.matched i) (T.pos i)
    (row_literal h₅ _ (T.start i)) (row_wind h₅ _ (T.start i))

def rowMotion (i : Fin m) : (T.rowLabels P h₅ h₆ hr i).Motion :=
  Path.label_motion P h₅ h₆ hr (T.matched i) (T.pos i)
    (row_literal h₅ _ (T.start i)) (row_wind h₅ _ (T.start i))

lemma row_word (i : Fin m) :
    (T.rowLabels P h₅ h₆ hr i).word = rowWord h₅ (T.chord i) (T.start i) := rfl

theorem row_strip (h₃ : 3 ≤ n) (i : Fin m) (hi : T.chord i = false) :
    (T.rowLabels P h₅ h₆ hr i).Strip h₃ := by
  refine strip_of_printed h₅ h₃ _ hi ?_
  rw [row_word,hi]
  exact (printed_winding h₅ (T.start i)).choose_spec.2.2

theorem side_formula (h₃ : 3 ≤ n) (i : Fin m) (hi : T.chord i = false)
    {t : ℝ} (ht : Real.sin t ≠ 0) (hs : Real.sin (Real.pi/n+t) ≠ 0) (x : space n) :
    (T.rowLabels P h₅ h₆ hr i).vary t (Label.special n t) x =
      Mirror.side (Real.pi/n) ((mirrorEdges h₃).mean x)
        (fun j => (mirrorEdges h₃).centered j x) (fun j => (mirrorEdges h₃).adjusted j x)
        (ZMod.finEquiv n (T.start i)) t :=
  (T.rowLabels P h₅ h₆ hr i).side_row h₅ h₃ hi (T.row_strip P h₅ h₆ hr h₃ i hi) ht hs x

lemma row_chord (i : Fin m) (hi : T.chord i = true) :
    (T.rowLabels P h₅ h₆ hr i).word = loops h₅ true (T.start i) := by
  rw [row_word,hi]
  rfl

end Layout
end Polygon.Transfer.Shear.Core

