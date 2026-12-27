import Polygon.OrbitShearAlignEquivariant
import Polygon.OrbitShearAlignRows
import Polygon.OrbitShearAlignChord
import Polygon.OrbitInnerFamily

/-! # From the one-cylinder formula to a specialized covector sum -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark
variable {n m r d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {O : Order n r (Fin m)} {T : Finset (Fin m)} {x : Fin m}
    {F : Fin m → Label n A} {g : DihedralGroup n} {s : Bool} {o : Fin m → ℕ}
    {u : ZMod n} {p : Fin m → ℝ} {hn : 3 ≤ n}

/-- Formula (G) at a single prescribed angle before placement. -/
def SideIdentity (hn : 3 ≤ n) (L : Label n A) (t : ℝ) : Prop :=
  ∀ y : space n, L.vary t (Label.special n t) y =
    edgeG hn ((ZMod.finEquiv n) L.j) t y

/-- The edge sequence with a common angle for each pair of equal depths. -/
def stringG (hn : 3 ≤ n) (d : ℕ) (u : ZMod n) (τ : ℕ → ℝ) (y : space n) :=
  ∑ j ∈ range (d+1), edgeG hn (u+j) (τ (min j (d-j))) y

theorem Run.sum_specialized (H : O.Run F g s T o d u x) (hl : O.legal F) (hd : n ∣ d)
    (hf : ∀ i ∈ T, SideIdentity hn (F i) (p i))
    {τ : ℕ → ℝ} (hp : ∀ i ∈ T, p i = τ (o i)) (y : space n) :
    ∑ i ∈ T, (F i).vary (p i) (specialized F p i) (action n (O.symm i)⁻¹ y) =
      stringG hn d u τ (action n g⁻¹ y) := by
  unfold stringG
  rw [H.segment.choose_spec.sum_slots H.short H.size,← sum_reindexSide d s
    (fun j => edgeG hn (u+j) (τ (min j (d-j))) (action n g⁻¹ y))]
  apply sum_congr rfl
  intro j hj
  obtain ⟨_,hi,ho,he⟩ := H.row_slot hl hd (Nat.le_of_lt_succ (mem_range.mp hj))
  have hq := H.side _ hi
  rw [specialized,hq,if_neg (by decide : ¬false = true),hf _ hi, hp _ hi,ho,
    inv_mul_eq_iff_eq_mul.mp he,mul_inv_rev,map_mul]
  exact edgeG_copy hn _ _ _ _ (action n g⁻¹ y)

def closingForm (L : Label n A) (t : ℝ) (x : space n) :=
  L.form t (action n (closingCopy L.j)⁻¹ x)

omit [NeZero r] in
theorem closing_term (O : Order n r (Fin m)) {z : Fin m} (hc : (F z).chord = true)
    (p : Fin m → ℝ) (y : space n) :
    (F z).vary (p z) (specialized F p z) (action n (O.symm z)⁻¹ y) =
    closingForm (F z) (p z) (action n (O.chordFrame F z)⁻¹ y) := by
  rw [Label.vary,if_pos hc]
  exact form_factor z _ (O.chordFrame_rel F z) F p y

end Polygon.Transfer.Shear.Order

