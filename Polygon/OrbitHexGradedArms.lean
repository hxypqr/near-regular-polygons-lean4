import Polygon.OrbitHexGradedFastMap

/-! Applying the translation-block rule to the three explicit arms. -/
noncomputable section
namespace Polygon.Hexagon.Graded.Fast
open Physical Concrete OrbitMark Real
local instance : Fact (Nat.Prime 10009) := ⟨modulus_prime⟩

lemma inv_graph (i : Idx) : GraphR (√(prime i))⁻¹ (Concrete.residue i)⁻¹ := by
  have h := Graph.ofLift (inverse i)
  rw [map_inverse,map_inverse,(radical_values _).1,(radical_values _).2] at h
  unfold GraphR
  rw [Complex.ofReal_inv]
  exact h

lemma short_inv (j : Fin 14) :
    GraphR (√(radicand (parameters j)))⁻¹ (rootsMod j : K)⁻¹ :=
  inv_graph (Concrete.axis j)

lemma long_inv (j : Fin 12) :
    GraphR (√3 * √(radicand (trials j)))⁻¹ (6243 * (rootsMod (index j) : K))⁻¹ := by
  have h : GraphR (√3)⁻¹ (6243 : K)⁻¹ := by
    simpa only [prime,Concrete.residue,Nat.cast_ofNat] using inv_graph (some none)
  have h' := short_inv (index j)
  rw [show parameters (index j) = trials j by rw [index,trial_parameters]] at h'
  rw [mul_inv_rev,mul_inv_rev]
  exact h'.mul h

lemma period0 : Moves [0,2,4,0,2,4] (0) (9) := by
  intro a b
  simp only [Physical.run,id_eq,f0,f2,f4]
  congr 1 <;> ring

lemma period1 : Moves [1,3,5,1,3,5] (-9) (9) := by
  intro a b
  simp only [Physical.run,id_eq,f1,f3,f5]
  congr 1 <;> ring

lemma period2 : Moves [0,1,2,3,4,5] (-3) (6) := by
  intro a b
  simp only [Physical.run,id_eq,f0,f1,f2,f3,f4,f5]
  congr 1 <;> ring

lemma period3 : Moves [1,4] (-2) (4) := by
  intro a b
  simp only [Physical.run,id_eq,f1,f4]
  congr 1 <;> ring

lemma period4 : Moves [1,0,5,4,3,2] (3) (3) := by
  intro a b
  simp only [Physical.run,id_eq,f1,f0,f5,f4,f3,f2]
  congr 1 <;> ring

lemma period5 : Moves [0,3] (2) (2) := by
  intro a b
  simp only [Physical.run,id_eq,f0,f3]
  congr 1 <;> ring

variable {x : V} {y : Label → P}

lemma Tracks.short₀ (h : Tracks x y) :
    GraphR (Physical.diff (arm 0 1 (aux01 17)) (√(radicand 17)) x) (Fast.short₀ y) := by
  rw [scalar_correct]
  exact h.scalar (i:=0) (j:=1) (w:=aux01 17) (h.jump period0 (4*17) (h.initial 1)) (short_inv 0)

lemma Tracks.short₁ (h : Tracks x y) :
    GraphR (Physical.diff (arm 1 2 (aux12 24)) (√(radicand 24)) x) (Fast.short₁ y) := by
  rw [scalar_correct]
  exact h.scalar (i:=1) (j:=2) (w:=aux12 24) (h.jump period1 (4*24) (h.initial 2)) (short_inv 1)

lemma Tracks.long (h : Tracks x y) (j : Fin 12) (o : Bool) :
    GraphR (Physical.diff (lastArm (trials j) o) (√3*√(radicand (trials j))) x) (Fast.long y j o) := by
  cases o
  · have ht := h.jump period4 (4*trials j) (h.jump period5 (12*trials j) (h.initial 0))
    rw [← apply_append] at ht
    rw [lastArm,if_neg Bool.false_ne_true,scalar_correct]
    exact h.scalar ht (long_inv j)
  · have ht := h.jump period2 (4*trials j) (h.jump period3 (12*trials j) (h.initial 2))
    rw [← apply_append] at ht
    rw [lastArm,if_pos rfl,scalar_correct]
    exact h.scalar ht (long_inv j)

theorem Tracks.eval (h : Tracks x y) (j : Fin 12) (o : Bool) :
    GraphR (Physical.value (trials j) o x) (Fast.eval y j o) := by
  rw [← row_value (trials_pos j)]
  exact (h.short₀.add h.short₁).add (h.long j o)

end Polygon.Hexagon.Graded.Fast

