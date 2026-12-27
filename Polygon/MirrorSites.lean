import Polygon.Mirror
import Polygon.MirrorCopies

/-! There are two strings and exactly `n` residue classes of depths per string.
Any choice of common base on each grid generates the same space of changes. -/
noncomputable section
namespace Polygon.Mirror
open Real Module

abbrev Site (n : ℕ) := Fin 2 × Fin n

namespace Edges
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} [NeZero n]
    (D : Edges n E) (u : ℝ)

def atDepth (c j m : ℤ) : Dual ℝ E :=
  pairForm D.mean D.centered D.adjusted c j (shift n (angle n u c j) m)

def setting (i : Site n) (m : ℤ) : Dual ℝ E := D.atDepth u i.1.val i.2.val m

lemma depth_period (c j q m : ℤ) : D.atDepth u c (j+n*q) m = D.atDepth u c j m := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hτ : shift n (angle n u c (j+n*q)) m =
      shift n (angle n u c j) m + q*(2*π) := by
    unfold shift angle
    push_cast
    field_simp
    ring
  have hi : ((j+(n:ℤ)*q:ℤ) : ZMod n) = j := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  unfold atDepth pairForm radius
  simp only [hτ, hi, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
    ← add_assoc (π/(n:ℝ)) _ ((q:ℝ)*(2*π)), sin_add_int_mul_two_pi]

lemma setting_repr (c j : ℤ) (hc : c = 0 ∨ c = 1) :
    ∃ i : Site n, ∀ m, D.atDepth u c j m = D.setting u i m := by
  have hn : 0 < (n:ℤ) := by exact_mod_cast NeZero.pos n
  have h₀ := Int.emod_nonneg j hn.ne'
  have h₁ := Int.emod_lt_of_pos j hn
  let a : Fin n := ⟨(j%n).toNat, by omega⟩
  let b : Fin 2 := ⟨c.toNat, by omega⟩
  have ha : (a.val:ℤ) = j%n := by simp [a, h₀]
  have hb : (b.val:ℤ) = c := by simp [b, show 0 ≤ c by omega]
  refine ⟨(b,a), fun m => ?_⟩
  change D.atDepth u c j m = D.atDepth u b.val a.val m
  rw [ha, hb, ← D.depth_period u c (j%n) (j/n), Int.emod_add_mul_ediv]

lemma moves_span (base : Site n → ℤ) :
    Submodule.span ℝ (Copies.moves (D.setting u) base) = D.span u := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨i,m,rfl⟩
    exact pairwise_mem u D.mean D.centered D.adjusted i.1.val i.2.val m (base i)
      (by have := i.1.isLt; omega)
  · unfold span forms
    rw [Submodule.span_le]
    rintro v ⟨c,j,m,hc,rfl⟩
    obtain ⟨i,hi⟩ := D.setting_repr u c j hc
    have hv (s : ℤ) : D.setting u i s - D.setting u i (base i) ∈
        Submodule.span ℝ (Copies.moves (D.setting u) base) :=
      Submodule.subset_span ⟨i,s,rfl⟩
    have hm := Submodule.sub_mem _ (hv m) (hv 0)
    rw [sub_sub_sub_cancel_right, ← hi, ← hi] at hm
    simpa [atDepth, difference, shift] using hm

variable {u}

/-- Every mirror pair annihilates the alternating vector before taking differences. -/
lemma setting_zero (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    {e : E} (he : D.IsAlternatingVector e) (i : Site n) (m : ℤ) :
    D.setting u i m e = 0 := by
  have ha := (D.mem_annihilator hn h₆ hu e).mpr ⟨he.1,D.alternating_vector he⟩
  obtain ⟨h₁,h₂,h₃⟩ := (forms_kernel u D.mean D.centered D.adjusted hn h₆ hu D.sum_centered e).mp ha
  simp [setting, atDepth, pairForm, h₁, h₂, h₃]

lemma initial_apply (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    {e : E} (he : D.IsAlternatingVector e) (base : Site n → ℤ) (w : Dual ℝ E) (r : ℕ) :
    Copies.initial (D.setting u) base w r e = w e := by
  simp only [Copies.initial, Copies.total, LinearMap.add_apply, LinearMap.sum_apply,
    D.setting_zero hn h₆ hu he, Finset.sum_const_zero, add_zero]

/-- The fixed contribution may include all unused copies as well as the chord. -/
def Transverse (w : Dual ℝ E) : Prop :=
  Odd n ∨ ∃ e, D.IsAlternatingVector e ∧ w e ≠ 0

theorem generate [FiniteDimensional ℝ E] (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    (base : Site n → ℤ) {w : Dual ℝ E} (hw : D.Transverse w) (r : ℕ) :
    Submodule.span ℝ (insert (Copies.initial (D.setting u) base w r)
      (Copies.moves (D.setting u) base)) = ⊤ := by
  rw [Submodule.span_insert, D.moves_span, sup_comm]
  rcases hw with ho | ⟨e,he,hwe⟩
  · rw [D.odd_span hn h₆ hu ho, top_sup_eq]
  · apply D.extra_span hn h₆ hu he
    rw [D.initial_apply hn h₆ hu he]
    exact hwe

end Edges
end Polygon.Mirror

