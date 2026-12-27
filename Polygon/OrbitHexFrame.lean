import Polygon.Generation

/-! # Selecting the highest component of a hexagonal heat annihilator

The input is entirely polynomial. Complex columns are represented
by their real and imaginary parts in a real presentation. -/
noncomputable section
namespace Polygon
namespace Hexagon
open Finset Module Wave

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] {n : ℕ} {P : Presentation E U n}

/-- Real and imaginary parts of the six lists of homogeneous generators. -/
structure Frame (P : Presentation E U n) where
  realPart : ∀ i : Fin 6, Fin (width i) → U
  imagPart : ∀ i : Fin 6, Fin (width i) → U
  covers : ∀ (i : Fin 6) (ξ : Dual ℝ E),
    P.project (power (i.val+1) ξ) ∈ Submodule.span ℝ
      (Set.range (realPart i) ∪ Set.range (imagPart i))

namespace Frame

variable (F : Frame P)

def value (L : Dual ℝ U) (i : Fin 6) (j : Fin (width i)) : ℂ :=
  ⟨L (F.realPart i j), L (F.imagPart i j)⟩

theorem detected (L : Dual ℝ U) (i : Fin 6) (ξ : Dual ℝ E)
    (h : symbol (L.comp P.project) (i.val+1) ξ ≠ 0) :
    F.value L i ≠ 0 := by
  intro he
  have hk : Submodule.span ℝ (Set.range (F.realPart i) ∪ Set.range (F.imagPart i)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact congrArg Complex.re (congrFun he j)
    · exact congrArg Complex.im (congrFun he j)
  exact h (hk (F.covers i ξ))

theorem highest (hn : n = 6) (h₀ : P.project 1 = 0) (L : Dual ℝ U) (hL : L ≠ 0) :
    ∃ i : Fin 6, F.value L i ≠ 0 ∧
      ∀ j ≤ n, i.val+1 < j → ∀ ξ, symbol (L.comp P.project) j ξ = 0 := by
  obtain ⟨d,hd,⟨ξ,hξ⟩,ht⟩ := P.highest hL
  cases d with
  | zero =>
    exfalso
    apply hξ
    rw [symbol,show power 0 ξ = 1 by ext x; simp [power],LinearMap.comp_apply,h₀,map_zero]
  | succ k =>
    let i : Fin 6 := ⟨k,by omega⟩
    exact ⟨i,F.detected L i ξ hξ,ht⟩

/-- The coefficient in the real part of a complex matrix product. -/
def reRow (i : Fin 6) (m : Fin (width i) → ℂ) : U :=
  ∑ j, ((m j).re • F.realPart i j - (m j).im • F.imagPart i j)

def imRow (i : Fin 6) (m : Fin (width i) → ℂ) : U :=
  ∑ j, ((m j).re • F.imagPart i j + (m j).im • F.realPart i j)

theorem pairing (L : Dual ℝ U) (i : Fin 6) (m : Fin (width i) → ℂ) :
    (∑ j, m j * F.value L i j) = Complex.mk (L (F.reRow i m)) (L (F.imRow i m)) := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,reRow,value,map_sum,map_sub,map_smul,smul_eq_mul]
  · simp only [Complex.im_sum,Complex.mul_im,imRow,value,map_sum,map_add,map_smul,smul_eq_mul]

end Frame
end Hexagon
end Polygon
