import Polygon.OrbitEdgeMotion
import Polygon.OrbitEdgeWordGeneration

/-! # Continuation of the actual closing-chord variation

The data at integral twists are obtained by differentiating squared
lengths between moving vertices. The unique polynomial extension of
these data is the numerator in the final meromorphic specialization.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Module Polynomial OrbitMetric

theorem grid_unique {f g : ℝ × ℝ → ℝ} {d k : ℕ}
    (hf : Grid.Degree d f) (hg : Grid.Degree k g)
    (h : ∀ i j : ℕ, f (i,j) = g (i,j)) : f = g := by
  have h₁ (j : ℕ) (a : ℝ) : f (a,j) = g (a,j) := by
    obtain ⟨p,hp⟩ := hf.line (0,j) (1,0)
    obtain ⟨q,hq⟩ := hg.line (0,j) (1,0)
    have he : p = q := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℝ))).mono
      rintro _ ⟨i,rfl⟩
      change p.eval (i:ℝ) = q.eval (i:ℝ)
      simpa [hp,hq] using h i j
    have ht : p.eval a = q.eval a := by rw [he]
    simpa [hp,hq] using ht
  funext z
  obtain ⟨a,b⟩ := z
  obtain ⟨p,hp⟩ := hf.line (a,0) (0,1)
  obtain ⟨q,hq⟩ := hg.line (a,0) (0,1)
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℝ))).mono
    rintro _ ⟨j,rfl⟩
    change p.eval (j:ℝ) = q.eval (j:ℝ)
    simpa [hp,hq] using h₁ j a
  have ht : p.eval b = q.eval b := by rw [he]
  simpa [hp,hq] using ht

def MatchesGrid (r : ℕ → ℕ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  (∃ d, Grid.Degree d f) ∧ ∀ i j : ℕ, f (i,j) = r i j

open scoped Classical in
def continuation (r : ℕ → ℕ → ℝ) : ℝ × ℝ → ℝ :=
  if h : ∃ f, MatchesGrid r f then h.choose else 0

theorem continuation_eq {r : ℕ → ℕ → ℝ} {f : ℝ × ℝ → ℝ} (hf : MatchesGrid r f) :
    continuation r = f := by
  have h : ∃ f, MatchesGrid r f := ⟨_,hf⟩
  obtain ⟨d,hd⟩ := h.choose_spec.1
  obtain ⟨k,hk⟩ := hf.1
  rw [continuation,dif_pos h]
  exact grid_unique hd hk fun i j => (h.choose_spec.2 i j).trans (hf.2 i j).symm

variable {n : ℕ} [NeZero n]

structure Physical (n : ℕ) [NeZero n] extends Development n where
  transitions : space n → Segment ↥(space n) → ℝ → Plane ≃ᵢ Plane
  frames : ∀ x, word.compatible (transitions x) x

namespace Physical
variable (D : Physical n)

def measured (x : space n) (i j : ℕ) :=
  (1:ℝ)/2 * deriv (fun t => ‖D.word.travel (D.transitions x) (i,j) t
    (endpoint x (1+1) t) - endpoint x 0 t‖^2) 0

theorem measured_eq (x : space n) (i j : ℕ) :
    D.measured x i j = D.toDevelopment.numerator i j x := by
  have he := D.word.chord_length_square (D.transitions x) x (D.frames x) (i,j)
  rw [measured,he.deriv,Development.numerator]
  push_cast
  ring

theorem continued (x : space n) : continuation (D.measured x) =
    fun z => D.toDevelopment.numerator z.1 z.2 x := by
  apply continuation_eq
  exact ⟨D.word.numerator_polynomial _ _ _ x,fun i j => (D.measured_eq x i j).symm⟩

def variation (b u : ℝ) (x : space n) :=
  continuation (D.measured x) (outer n (ratio n b) u,b) / signedLength n b u

theorem variation_eq (b u : ℝ) (x : space n) :
    D.variation b u x = D.toDevelopment.form b u x := by
  rw [variation,D.continued,Development.form,LinearMap.smul_apply,smul_eq_mul,
    div_eq_mul_inv,mul_comm]

end Physical
end Closing
end OrbitMark
end Polygon
