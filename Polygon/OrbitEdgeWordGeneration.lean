import Polygon.OrbitEdgeWordPolynomial
import Polygon.OrbitEdgeGeneration

/-! # Generation using finite developed words

At span two the inner shear has angle 2π/n. The outer exponent is
recovered from the double-pole parameter. Both the length denominator
and the polynomial numerator are computed from the geometric data.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Real Set Module OrbitFactor

variable {n : ℕ}

def scale (n : ℕ) := 2*(n:ℝ)*(2*cot (π/n))
def horizontal (n : ℕ) (b : ℝ) := 2*cos (π/n) * (scale n*b*sin (2*(π/n))^2)
def vertical (n : ℕ) (b : ℝ) :=
  2*cos (π/n) * (1-scale n*b*sin (2*(π/n))*cos (2*(π/n)))
def ratio (n : ℕ) (b : ℝ) := vertical n b / horizontal n b
def signedLength (n : ℕ) (b u : ℝ) := -horizontal n b / sin (tau n u)

theorem scale_pos (hn : 5 ≤ n) : 0 < scale n := by
  have hh := cos_half_pos (show 3 ≤ n by omega)
  have hs : 0 < sin (π/n) := sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self pi_pos (by exact_mod_cast (show 1 < n by omega)))
  unfold scale
  rw [cot_eq_cos_div_sin]
  positivity

theorem horizontal_pos (hn : 5 ≤ n) {b : ℝ} (hb : 0 < b) : 0 < horizontal n b := by
  have hc := cos_half_pos (show 3 ≤ n by omega)
  have hm : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hs : 0 < sin (2*(π/n)) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    exact (mul_lt_mul_of_pos_right hm pi_pos).trans_eq (mul_comm _ _)
  have hk := scale_pos hn
  unfold horizontal
  positivity

theorem outer_spec (hn : 5 ≤ n) (b u : ℝ) :
    scale n * outer n (ratio n b) u = -cot (tau n u) - ratio n b :=
  mul_div_cancel₀ _ (scale_pos hn).ne'

theorem developed_vector (hn : 5 ≤ n) {b u : ℝ} (hb : 0 < b) (hu : tau n u ∈ Ioo 0 π) :
    horizontal n b = -signedLength n b u * sin (tau n u) ∧
    vertical n b + scale n * outer n (ratio n b) u * horizontal n b =
      signedLength n b u * cos (tau n u) := by
  have hs := (sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'
  have hx := (horizontal_pos hn hb).ne'
  rw [outer_spec hn,cot_eq_cos_div_sin,ratio,signedLength]
  constructor <;> field_simp
  ring

variable [NeZero n]

structure Development (n : ℕ) [NeZero n] where
  word : Word ↥(space n)
  untwisted : word.wind (0,0) = 1
  inside : Set ℝ
  many : inside.Infinite
  positive : ∀ b ∈ inside, 0 < b
  angles : ℝ → Set ℝ
  uncountable : ∀ b ∈ inside, ¬(angles b).Countable
  strip : ∀ b ∈ inside, ∀ u ∈ angles b, tau n u ∈ Ioo 0 π

namespace Development
variable (D : Development n)

def domain : Domain n :=
  ⟨D.inside,D.many,D.angles,D.uncountable,D.strip,ratio n⟩

def numerator (a b : ℝ) :=
  (D.word.eval (a,b)).numerator (chordVector n) (vertex n (1+1)) (chordDelta n).toLinearMap

theorem origin (x : space n) : D.numerator 0 0 x = inner ℝ (chordVector n) (chordDelta n x) := by
  have hw := D.word.eval_wind (0,0)
  simp only [D.untwisted,Int.cast_zero] at hw
  rw [numerator,hw,Segment.numerator_one]
  rfl

def form (b u : ℝ) : Dual ℝ ↥(space n) :=
  (signedLength n b u)⁻¹ • D.numerator (outer n (ratio n b) u) b

def family (h : 5 ≤ n) : Family n where
  domain := D.domain
  numerator := D.numerator
  polynomial x := D.word.numerator_polynomial _ _ _ x
  origin := D.origin
  length := signedLength n
  form := D.form
  specialize b u hv x := by
    have ht := D.strip b hv.1 u hv.2.1
    have hs := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    have hx := (horizontal_pos h (D.positive b hv.1)).ne'
    have hl : signedLength n b u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx) hs
    change D.numerator (outer n (ratio n b) u) b x = _
    rw [form,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hl,one_mul]

end Development

end Closing
end OrbitMark

namespace OrbitFactor.MarkedSeries
open OrbitMark OrbitMark.Closing

variable {n : ℕ} [NeZero n] {hn : 3 ≤ n} {R : Body} {hR : Regular n R}
    (S : MarkedSeries hn hR)

/-- The remaining two-string spectral input with all choices of shifts. -/
def WordRelations (h : 5 ≤ n) : Prop :=
  ∀ d, 0 < d → d ≤ n → ∃ D : Development n,
    ∀ b u, D.domain.valid b u → ∀ choice : Fin d → Mirror.Site n → ℤ,
      Nonempty (Residues (Dihedral.invariants hn) (S.fullRow (Dihedral.invariants hn))
        d u ((D.family h).total hn b u choice))

theorem generation_from_words (h : 5 ≤ n) (h₆ : n ≠ 6) (hr : S.WordRelations h) :
    Generation (S.fullRow (Dihedral.invariants hn)) n := by
  apply S.generation h h₆
  intro d hd hk
  obtain ⟨D,hD⟩ := hr d hd hk
  exact ⟨D.family h,hD⟩

end OrbitFactor.MarkedSeries
end Polygon
