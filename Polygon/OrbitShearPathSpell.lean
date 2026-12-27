import Polygon.OrbitShearPathSpin

/-! Spelling a nested word as an actual list of sides. Once each
fixed letter is read as a translation word at the regular polygon,
the expanded list gives the correct moving isometry for every mark. -/
noncomputable section
namespace Polygon.Transfer.Shear.Path
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]
abbrev Reader (n : ℕ) := Segment ↥(space n) → List (Fin n)

variable (R : Reader n)

def literal : Word ↥(space n) → Prop
  | .fixed A => Translation (R A) ∧ atom (R A) = A
  | .join U W => literal U ∧ literal W
  | .loops _ W => literal W

def spell (z : ℤ × ℤ) : Word ↥(space n) → List (Fin n)
  | .fixed A => R A
  | .join U W => spell z U ++ spell z W
  | .loops m W => power (spell z W) (m.1*z.1+m.2*z.2)

def transitions (x : space n) (A : Segment ↥(space n)) (t : ℝ) := iso (t • x) (R A)

variable {R} {W : Word ↥(space n)}

lemma compatible (hn : 3 ≤ n) (h : literal R W) (x : space n) :
    W.compatible (transitions R x) x := by
  induction W with
  | fixed A =>
    obtain ⟨ht,he⟩ := h
    have hd := develops hn ht x
    rw [he] at hd
    exact hd
  | join U W ha hb => exact ⟨ha h.1,hb h.2⟩
  | loops m W ih => exact ih h

lemma travel_eq (R : Reader n) (W : Word ↥(space n)) (x : space n)
    (z : ℤ × ℤ) (t : ℝ) :
    W.travel (transitions R x) z t = iso (t • x) (spell R z W) := by
  induction W with
  | fixed A => rfl
  | join U W ha hb => rw [Word.travel,Pi.mul_apply,ha,hb,spell,iso_append]
  | loops m W ih =>
    rw [Word.travel,spell,iso_power,← ih]
    exact map_zpow (Pi.evalMonoidHom (fun _ : ℝ => Plane ≃ᵢ Plane) t) _ _

lemma develop_eq (hn : 3 ≤ n) (h : literal R W) (z : ℤ × ℤ) (p : Plane) :
    develop (spell R z W) p = p + (W.wind z).v := by
  have hd := (W.develops _ (compatible hn h 0) z).base p
  rw [travel_eq,zero_smul,iso_base,Word.eval_wind] at hd
  exact hd

end Polygon.Transfer.Shear.Path
