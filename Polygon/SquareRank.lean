import Polygon.SquareBounds

/-! The normalized matrix in the seven invariant coordinates of the square.
The first two rows are reduced by area and perimeter. Each even row is
divided by its nonzero stretching coefficient squared. Odd rows retain
the three nuisance coefficients in the even block. -/
noncomputable section
namespace Polygon.Square
open Set
abbrev Row := Fin 7 → ℝ

def evenRow (r : ℝ) : Row := ![0,0,1,2*r,r^2,0,0]
def oddRow (r : ℝ) (w : Fin 3 → ℝ) : Row := ![0,0,w 0,w 1,w 2,1,2*r]
def areaRow : Row := ![1,0,0,0,0,0,0]
def perimeterRow (a : ℝ) (w : Fin 5 → ℝ) : Row := ![a,1,w 0,w 1,w 2,w 3,w 4]

theorem vandermonde {x y z a b c : ℝ} (h₁ : b < a) (h₂ : a < c)
    (ha : x + 2*a*y + a^2*z = 0) (hb : x + 2*b*y + b^2*z = 0)
    (hc : x + 2*c*y + c^2*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have u : 2*y+(a+b)*z = 0 := by
    apply (mul_eq_zero.mp (show (a-b)*(2*y+(a+b)*z) = 0 by
      linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr h₁.ne')
  have v : 2*y+(c+a)*z = 0 := by
    apply (mul_eq_zero.mp (show (c-a)*(2*y+(c+a)*z) = 0 by
      linear_combination hc - ha)).resolve_left (sub_ne_zero.mpr h₂.ne')
  have hz := (mul_eq_zero.mp (show (c-b)*z = 0 by
    linear_combination v-u)).resolve_left (sub_ne_zero.mpr (h₁.trans h₂).ne')
  simp only [hz, mul_zero, add_zero] at u ha
  have hy : y = 0 := by linarith
  exact ⟨by simpa [hy] using ha, hy, hz⟩

theorem span_of_splittings {a b c u v : ℝ} (ha : EvenEstimate 1 3 a)
    (hb : EvenEstimate 2 4 b) (hc : EvenEstimate 1 5 c)
    (hu : OddEstimate 1 2 u) (hv : OddEstimate 1 4 v)
    (l : ℝ) (p : Fin 5 → ℝ) (w w' : Fin 3 → ℝ) :
    Submodule.span ℝ ({areaRow, perimeterRow l p, evenRow a, evenRow b, evenRow c,
      oddRow u w, oddRow v w'} : Set Row) = ⊤ := by
  obtain ⟨⟨ha₁, ha₂⟩, ⟨_, hb₂⟩, ⟨hc₁, _⟩, ⟨_,hu₂⟩, ⟨hv₁,_⟩⟩ := intervals ha hb hc hu hv
  by_contra h
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let f : Row := fun i => L (Pi.single i 1)
  have he (r : Row) : L r =
      r 0*f 0+r 1*f 1+r 2*f 2+r 3*f 3+r 4*f 4+r 5*f 5+r 6*f 6 := by
    have hrep : r = ∑ i, r i • (Pi.single i 1 : Row) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv => lhs; rw [hrep, map_sum]
    simp [map_smul, f, Fin.sum_univ_succ, add_assoc]
  have hh (r) (hr : r ∈ ({areaRow, perimeterRow l p, evenRow a, evenRow b, evenRow c,
      oddRow u w, oddRow v w'} : Set Row)) : L r = 0 := hker (Submodule.subset_span hr)
  have ev (r) (hr : r = a ∨ r = b ∨ r = c) : f 2 + 2*r*f 3 + r^2*f 4 = 0 := by
    have h0 := hh (evenRow r) (by rcases hr with rfl|rfl|rfl <;> simp)
    rw [he] at h0
    simpa [evenRow] using h0
  obtain ⟨hx, hy, hz⟩ := vandermonde (hb₂.trans ha₁) (ha₂.trans hc₁)
    (ev a (by simp)) (ev b (by simp)) (ev c (by simp))
  have h₁ := hh (oddRow u w) (by simp)
  have h₂ := hh (oddRow v w') (by simp)
  rw [he] at h₁ h₂
  simp [oddRow, hx, hy, hz] at h₁ h₂
  have h₆ : f 6 = 0 := (mul_eq_zero.mp (show (2*v-2*u)*f 6 = 0 by
    linear_combination h₂ - h₁)).resolve_left (by linarith)
  have h₅ : f 5 = 0 := by simpa [h₆] using h₁
  have h₀ := hh areaRow (by simp)
  rw [he] at h₀
  simp [areaRow] at h₀
  have hw := hh (perimeterRow l p) (by simp)
  rw [he] at hw
  simp [perimeterRow, h₀,hx,hy,hz,h₅,h₆] at hw
  apply hL
  apply LinearMap.ext
  intro r
  rw [he]
  simp [h₀,hw,hx,hy,hz,h₅,h₆]

end Polygon.Square
