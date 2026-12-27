import Polygon.MirrorRows

/-! The span of one-grid differences, formulated in the algebraic dual. -/
noncomputable section
namespace Polygon.Mirror
open Real Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (u : ℝ) (S : Dual ℝ E) (A B : ZMod n → Dual ℝ E)

/-- The first variation of a mirror pair as a covector. -/
def pairForm (c j : ℤ) (τ : ℝ) : Dual ℝ E :=
  cos τ • (A (c+j) + A (c-j)) + sin τ • (B (c+j) + B (c-j)) +
    (2 * radius (π/n) τ) • S

lemma pairForm_apply (c j : ℤ) (τ : ℝ) (x : E) :
    pairForm S A B c j τ x = row (S x) (fun i => A i x) (fun i => B i x) c j τ := by
  simp only [pairForm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, row, side]
  ring

def difference (c j m : ℤ) : Dual ℝ E :=
  pairForm S A B c j (shift n (angle n u c j) m) - pairForm S A B c j (angle n u c j)

/-- Differences with the point `m = 0` generate all pairwise differences on each grid. -/
def forms : Submodule ℝ (Dual ℝ E) :=
  Submodule.span ℝ {w | ∃ c j m : ℤ, (c = 0 ∨ c = 1) ∧ w = difference u S A B c j m}

lemma mem_forms (c j m : ℤ) (hc : c = 0 ∨ c = 1) :
    difference u S A B c j m ∈ forms u S A B :=
  Submodule.subset_span ⟨c,j,m,hc,rfl⟩

lemma pairwise_mem (c j m l : ℤ) (hc : c = 0 ∨ c = 1) :
    pairForm S A B c j (shift n (angle n u c j) m) -
      pairForm S A B c j (shift n (angle n u c j) l) ∈ forms u S A B := by
  have h := (forms u S A B).sub_mem (mem_forms u S A B c j m hc) (mem_forms u S A B c j l hc)
  simpa only [difference, sub_sub_sub_cancel_right] using h

lemma mem_coannihilator (x : E) :
    x ∈ (forms u S A B).dualCoannihilator ↔
      Flat u (S x) (fun i => A i x) (fun i => B i x) := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h c hc j m
    have he := h _ (mem_forms u S A B c j m hc)
    simpa only [difference, LinearMap.sub_apply, pairForm_apply, sub_eq_zero] using he
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c,j,m,hc,rfl⟩ := hw
      simp only [difference, LinearMap.sub_apply, pairForm_apply, h c hc j m, sub_self]
    | zero => rfl
    | add u v _ _ hu hv => rw [LinearMap.add_apply, hu, hv, add_zero]
    | smul a u _ hu => rw [LinearMap.smul_apply, hu, smul_zero]

theorem forms_kernel [NeZero n] (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    (ha : ∀ x, ∑ j, A j x = 0) (x : E) :
    x ∈ (forms u S A B).dualCoannihilator ↔
      S x = 0 ∧ (∀ j, A j x = 0) ∧ (∀ j, B j x = 0) := by
  rw [mem_coannihilator]
  refine ⟨mirror_zero hn h₆ hu (ha x), ?_⟩
  rintro ⟨hs,hA,hB⟩ c hc j m
  simp [row, side, hs, hA, hB]

end Polygon.Mirror

