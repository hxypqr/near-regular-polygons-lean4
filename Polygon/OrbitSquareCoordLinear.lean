import Polygon.OrbitSquareCoordPhysical
import Polygon.OrbitSquareCoordRows

/-! # From the diagonal-axis generators to the paper's seven rows -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open Module Finset

def transition : Square.Row →ₗ[ℝ] Square.Row where
  toFun r := ![2*c*r 0,4*r 1,-2*r 0+8*r 5,4*c*(r 6-2*r 1),
    -16*r 4,-2*r 0+2*r 2,8*c*(r 3-2*r 1)]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' t x := by ext i; fin_cases i <;> simp <;> ring

lemma transition_injective : Function.Injective transition := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have h (i : Fin 7) := congrFun hx i
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  have h₆ := h 6
  simp [transition,c_pos.ne'] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  funext i
  fin_cases i <;> simp <;> linarith

def transitionEquiv : Square.Row ≃ₗ[ℝ] Square.Row :=
  LinearEquiv.ofBijective transition ⟨transition_injective,
    LinearMap.surjective_of_injective transition_injective⟩

variable {ι : Type} [Fintype ι] (A : Invariants 4 ι)

def paperEquiv : Square.Row ≃ₗ[ℝ] Row ι := transitionEquiv.trans (rowEquiv A)

def P (i : Fin 7) := A.projection.project (generators i)

lemma paperEquiv_apply (r : Square.Row) :
    paperEquiv A r = (2*c*r 0) • P A 0 + (4*r 1) • P A 1 +
      (-2*r 0+8*r 5) • P A 2 + (4*c*(r 6-2*r 1)) • P A 3 +
      (-16*r 4) • P A 4 + (-2*r 0+2*r 2) • P A 5 + (8*c*(r 3-2*r 1)) • P A 6 := by
  change rowEquiv A (transition r) = _
  rw [rowEquiv_apply]
  simp [transition,P,Fin.sum_univ_succ,add_assoc]

lemma raw (i : Fin 7) : HasRow A (generators i) 0 (P A i) := by
  have hg : generators i ∈ Algebra.adjoin ℝ (Set.range A.p) := by
    rw [adjoin_eq A]
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  have he : generators i 0 = 0 := by fin_cases i <;> simp [generators,seven,coord]
  exact he ▸ HasRow.polynomial A hg

lemma ha : HasRow A a 0 (c • P A 0) := by
  have h := (raw A 0).scale c
  rw [mul_zero] at h
  exact h

lemma hl : HasRow A l 1 (c • P A 0) := by
  have h := (HasRow.const A 1).add (ha A)
  rw [add_zero,zero_add] at h
  exact h

lemma hw : HasRow A w 0 ((4:ℝ) • P A 1) := by
  apply HasRow.congr (f:=fun x => 4 * generators 1 x)
    (by simpa only [mul_zero] using (raw A 1).scale 4)
  apply Filter.Eventually.of_forall
  intro x
  change u x ^2 + v x ^2 = 4*(coord 3 x ^2 + coord 4 x ^2)
  unfold u v
  rw [mul_pow,mul_pow,neg_sq,c_sq]
  ring

lemma hb2 : HasRow A (fun x => b x ^2) 0 ((2:ℝ) • P A 5) := by
  apply HasRow.congr (f:=fun x => 2 * generators 5 x)
    (by simpa only [mul_zero] using (raw A 5).scale 2)
  apply Filter.Eventually.of_forall
  intro x
  change (c * coord 2 x)^2 = 2 * coord 2 x ^2
  rw [mul_pow,c_sq]

lemma hz2 : HasRow A (fun x => z x ^2) 0 ((8:ℝ) • P A 2) := by
  apply HasRow.congr (f:=fun x => 8 * generators 2 x)
    (by simpa only [mul_zero] using (raw A 2).scale 8)
  apply Filter.Eventually.of_forall
  intro x
  change (-2*c * coord 1 x)^2 = 8 * coord 1 x ^2
  rw [mul_pow,mul_pow,c_sq]
  ring

lemma d_eq (x : Slice) : d x = 8 * coord 3 x * coord 4 x := by
  unfold d u v
  rw [mul_pow,mul_pow,neg_sq,c_sq]
  ring

lemma hbd : HasRow A (fun x => b x * d x) 0 ((8*c) • P A 6) := by
  apply HasRow.congr (f:=fun x => 8*c * generators 6 x)
    (by simpa only [mul_zero] using (raw A 6).scale (8*c))
  apply Filter.Eventually.of_forall
  intro x
  change c * coord 2 x * d x = 8*c * (coord 2 x * coord 3 x * coord 4 x)
  rw [d_eq]
  ring

lemma hd2 : HasRow A (fun x => d x ^2) 0 ((-16:ℝ) • P A 4) := by
  have h := (((raw A 1).sq).sub (raw A 4)).scale 16
  simp only [zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero,zero_sub,mul_zero,
    smul_neg,← neg_smul,neg_zero] at h
  apply h.congr
  apply Filter.Eventually.of_forall
  intro x
  change d x ^2 = 16 * ((coord 3 x ^2 + coord 4 x ^2)^2 - (coord 3 x ^2 - coord 4 x ^2)^2)
  rw [d_eq]
  ring

lemma hzuv : HasRow A (fun x => z x * u x * v x) 0 ((4*c) • P A 3) := by
  apply HasRow.congr (f:=fun x => 4*c * generators 3 x)
    (by simpa only [mul_zero] using (raw A 3).scale (4*c))
  apply Filter.Eventually.of_forall
  intro x
  change z x * u x * v x = 4*c * (coord 1 x * (coord 3 x ^2 - coord 4 x ^2))
  unfold z u v
  linear_combination (2*c*coord 1 x*((coord 3 x)^2-(coord 4 x)^2)) * c_sq

lemma hdet : HasRow A det 1 (paperEquiv A Square.areaRow) := by
  have h := (((hl A).sq).sub (hb2 A)).sub ((hz2 A).scale (1/4))
  norm_num at h
  convert h using 1
  · rfl
  rw [paperEquiv_apply]
  simp [Square.areaRow]
  module

end OrbitFactor.Quad.Physical
end Polygon
