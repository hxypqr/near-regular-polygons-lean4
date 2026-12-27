import Polygon.OrbitCylinderFamily
import Polygon.OrbitShearAlignCatalog

/-! # The finite list of arm types for each requested differential order -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Filter Order
variable {n d m : ℕ} [NeZero n] {A : Piece n → Prop} {D : Axis.Atlas n}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

def chordAt (n d : ℕ) (i : Fin (4*(d*n)+3)) : Bool :=
  decide (i = Fin.last (4*(d*n)+2))

def templates (n d b : ℕ) [NeZero n] := ∃ T : Layout n (4*(d*n)+3),
  T.chord = chordAt n d ∧ T.start = (fun _ => 0) ∧ T.b = fun _ => b

lemma many_templates (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (d : ℕ) :
    {b : ℕ | templates n d b}.Infinite := by
  intro hf
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨b,hb,hu⟩ := ((eventually_gt_atTop M).and
    (layout h₅ h₆ (chordAt n d) (fun _ => 0))).exists
  exact hb.not_ge (hM (show b ∈ {b : ℕ | templates n d b} from hu))

def Complete {k : ℕ} [NeZero m] (F : Fin m → Label n A) (O : Fin k → Order n m (Fin m)) :=
  Function.Injective O ∧ ∀ Y, Y.legal F → ∃ i, O i = Y

/-- The only analytic input used for a fixed pattern is local propagation
along an exhaustive list of legal orders at selected integer twists. -/
def TraceTests (P : Axis.Pictures D A) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hr : D.Reflects)
    (hn : 3 ≤ n) (hR : Regular n R) :=
  ∀ (d : ℕ) (hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k),
      (∀ i, (O i).legal (T.rowLabels P h₅ h₆ hr)) →
      Complete (T.rowLabels P h₅ h₆ hr) O →
      T.LocalWaves P h₅ h₆ hr O hn hR hk (by have : 0 < d*n := Nat.mul_pos hd (by omega); omega)

/-- The atlas is used to isolate lengths. The analytic assumption is
restricted to the explicit integer family with one closing chord. -/
def CylinderData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hn : 3 ≤ n) (hR : Regular n R) :=
  ∃ (D : Axis.Atlas n) (A : Piece n → Prop) (P : Axis.Pictures D A) (hr : D.Reflects),
    TraceTests P h₅ h₆ hr hn hR

end Polygon.Transfer.Shear.Core

