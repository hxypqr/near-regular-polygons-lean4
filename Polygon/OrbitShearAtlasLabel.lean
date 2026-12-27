import Polygon.OrbitShearAtlasShort

/-! Construct the labels using only the actual displacements.
After alignment, no chain of two or more legs can remain. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression OrbitMark OrbitMark.Closing
variable {n b k : ℕ} {chord : Bool} {U : Target n} {D : Atlas n}

def Splits (D : Atlas n) (x y : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ d < 1 ∧ D.has (d*x) (d*y) ∧ D.has ((1-d)*x) ((1-d)*y)

theorem no_split (hn : 5 ≤ n) (hR : D.Reflects) (hm : Matches chord b U)
    {x y : ℝ} (hc : congruent U x y k) : ¬ Splits D x y := by
  rintro ⟨d,hd,h₁,h₂,h₃⟩
  have ha := Atlas.lower hn hR hm hc hd h₂
  have hb := Atlas.lower hn hR hm hc (sub_pos.mpr h₁) h₃
  linarith [(short hn chord).2]

variable [NeZero n] {A : Piece n → Prop}

/-- The displacements of allowed pieces and their positive cuts.
The two shorter pieces at a cut belong to the atlas but need
not be on the list of competitors against this particular target. -/
structure Pictures (D : Atlas n) (A : Piece n → Prop) where
  x : Piece n → ℝ
  y : Piece n → ℝ
  member : ∀ p, A p → D.has (x p) (y p)
  metric : ∀ p, A p → (x p)^2+(y p)^2 = p.len^2
  cut : ∀ p, A p → p.rest ≠ [] → Splits D (x p) (y p)

namespace Pictures
variable (P : Pictures D A)

def copies (U : Target n) (k : ℕ) (l : Leg n) : Prop :=
  A (Piece.single l) ∧ congruent U (P.x (Piece.single l)) (P.y (Piece.single l)) k

theorem readout (hn : 5 ≤ n) (hR : D.Reflects) (hm : Matches chord b U) :
    Readout D U A (P.copies U) := by
  intro p hp
  refine ⟨P.x p,P.y p,P.member p hp,P.metric p hp,fun k hk => ?_⟩
  have he : p.rest = [] := Classical.byContradiction fun h =>
    no_split hn hR hm hk (P.cut p hp h)
  refine ⟨he,?_⟩
  have he' : Piece.single p.start = p := by
    cases p with
    | mk l t ht => dsimp at he; subst t; rfl
  rw [copies,he']
  exact ⟨hp,hk⟩

theorem frames (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects) (hm : Matches chord b U) :
    Frames U A (P.copies U) :=
  D.frames hn hne hm.2.2 (P.readout hn hR hm)

/-- A direct constructor for the labels used by Prefix.extend. -/
def label (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects) (hm : Matches chord b U)
    (hb : 0 < b) (j : Fin n) (w : Word ↥(space n)) (leg : ℕ → Leg n)
    (hw : Wind chord j w) (hf : ∀ a, 0 < a → Fits chord j w a b (leg a)) :
    Label n A :=
  ⟨chord,j,b,hb,leg,w,hw,hf,P.copies U,⟨U,hm,P.frames hn hne hR hm⟩⟩

end Pictures
end Polygon.Transfer.Shear.Axis
