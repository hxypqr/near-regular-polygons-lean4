import Polygon.OrbitShearAlignTransition
import Polygon.OrbitShearAlignNumerator
import Polygon.OrbitShearAlignPhysical

/-! # One normalized physical development for all integer chord parameters -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing Real MeasureTheory
variable {n : ℕ} [NeZero n] {A : Piece n → Prop}

def chordAngles (n : ℕ) := Set.Ioo (-(M n + 3/2)) (-(M n + 3/2) + (n:ℝ)/2)

theorem chordAngles_large (n : ℕ) [NeZero n] : ¬(chordAngles n).Countable := by
  intro h
  have he := h.measure_zero (μ := (volume : Measure ℝ))
  rw [chordAngles,Real.volume_Ioo,add_sub_cancel_left] at he
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < (n:ℝ)/2))) he

theorem tau_mem {u : ℝ} (h : u ∈ chordAngles n) : tau n u ∈ Set.Ioo 0 π := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have e : u + M n + 3/2 ∈ Set.Ioo 0 ((n:ℝ)/2) := by
    rw [chordAngles,Set.mem_Ioo] at h
    constructor <;> linarith
  rw [tau]
  constructor
  · exact mul_pos (by positivity) e.1
  · apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left e.2 (by positivity : 0 < 2*π/n))
    field_simp

/-- The only assumptions on the set of allowed chord indices are positivity
and infinitude. The word, its frames, and the angle interval are fixed once. -/
def chordModel (j : Fin n) (W : Word ↥(space n)) (hW : W.wind (0,0) = 1)
    (S : Set ℕ) (hs : S.Infinite) (hp : ∀ b ∈ S, 0 < b) : Physical n where
  word := normalizeWord j W
  untwisted := normalize_wind j hW
  inside := (fun b : ℕ => (b:ℝ)) '' S
  many := hs.image (Nat.cast_injective (R:=ℝ)).injOn
  positive := by
    rintro _ ⟨b,hb,rfl⟩
    exact Nat.cast_pos.mpr (hp b hb)
  angles := fun _ => chordAngles n
  uncountable := fun _ _ => chordAngles_large n
  strip := fun _ _ _ hu => tau_mem hu
  transitions := rigidStep
  frames := fun x => rigidStep_compatible x _

theorem chordModel_form (L : Label n A) (hc : L.chord = true)
    {j : Fin n} {W : Word ↥(space n)} (hj : L.j = j) (hw : L.word = W)
    (hW : W.wind (0,0) = 1) (S : Set ℕ) (hs : S.Infinite) (hp : ∀ b ∈ S, 0 < b)
    (u : ℝ) (x : space n) :
    closingForm L (tau n u) x = (chordModel j W hW S hs hp).variation L.b u x := by
  subst j W
  rw [Physical.variation_eq,Development.form,LinearMap.smul_apply,closingForm,Label.form,
    LinearMap.smul_apply,Development.numerator]
  simp only [chordModel,normalize_numerator L hc,Label.exponent,X,Y,hc,if_true,Closing.outer,
    ratio,signedLength,Closing.scale,smul_eq_mul]
  rw [inv_div,div_neg_eq_neg_div,neg_div]

end Polygon.Transfer.Shear.Order

