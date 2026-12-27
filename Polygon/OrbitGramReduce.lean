import Polygon.Basic

/-! # Parametric elimination of one positive transverse direction

Bilinearity holds on each fibre. Analyticity and positivity are only
needed at a single base point in the parameter space. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Gram
open Real Filter Topology
open scoped ContDiff
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℕ} {d : D}

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Field (D : Type) (m : ℕ) := D → Vec m → Vec m → ℝ

structure Positive (B : Field D m) (d : D) : Prop where
  symm : ∀ t x y, B t x y = B t y x
  add : ∀ t x y z, B t (x+y) z = B t x z + B t y z
  scale : ∀ t (r : ℝ) x y, B t (r • x) y = r * B t x y
  pos : ∀ x, x ≠ 0 → 0 < B d x x
  smooth : ∀ x y : D → Vec m, ContDiffAt ℝ ω x d → ContDiffAt ℝ ω y d →
    ContDiffAt ℝ ω (fun t => B t (x t) (y t)) d

def head (m : ℕ) : Vec (m+1) := Fin.cons 1 0
def rest (x : Vec m) : Vec (m+1) := Fin.cons 0 x
def drop (x : Vec (m+1)) : Vec m := fun i => x i.succ

lemma split_vec (x : Vec (m+1)) : x = x 0 • head m + rest (drop x) := by
  ext i
  cases i using Fin.cases <;> simp [head,rest,drop]

variable {B : Field D (m+1)}

def lead (B : Field D (m+1)) (t : D) := B t (head m) (head m)
def coef (B : Field D (m+1)) (t : D) (x : Vec m) :=
  B t (rest x) (head m) / lead B t
def project (B : Field D (m+1)) (t : D) (x : Vec m) :=
  rest x + (-coef B t x) • head m
def lower (B : Field D (m+1)) : Field D m :=
  fun t x y => B t (project B t x) (project B t y)
def first (B : Field D (m+1)) (t : D) (x : Vec (m+1)) :=
  √(lead B t) * (x 0 + coef B t (drop x))

lemma rest_scale (r : ℝ) (x : Vec m) : rest (r • x) = r • rest x := by
  ext i
  cases i using Fin.cases <;> simp [rest]

lemma rest_add (x y : Vec m) : rest (x+y) = rest x + rest y := by
  ext i
  cases i using Fin.cases <;> simp [rest]

lemma rest_smooth {x : D → Vec m} (hx : ContDiffAt ℝ ω x d) :
    ContDiffAt ℝ ω (fun t => rest (x t)) d := by
  rw [contDiffAt_pi] at *
  intro i
  cases i using Fin.cases with
  | zero => simp only [rest,Fin.cons_zero]; exact contDiffAt_const
  | succ i => simp only [rest,Fin.cons_succ]; exact hx i

namespace Positive
variable (H : Positive B d)
include H

lemma lead_pos : 0 < lead B d :=
  H.pos _ (fun h => by simpa [head] using congrFun h 0)

lemma coef_scale (t : D) (r : ℝ) (x : Vec m) :
    coef B t (r • x) = r * coef B t x := by
  rw [coef,rest_scale,H.scale,mul_div_assoc,coef]

lemma coef_smooth {x : D → Vec m} (hx : ContDiffAt ℝ ω x d) :
    ContDiffAt ℝ ω (fun t => coef B t (x t)) d :=
  (H.smooth _ _ (rest_smooth hx) contDiffAt_const).div
    (H.smooth _ _ contDiffAt_const contDiffAt_const) H.lead_pos.ne'

lemma project_smooth {x : D → Vec m} (hx : ContDiffAt ℝ ω x d) :
    ContDiffAt ℝ ω (fun t => project B t (x t)) d :=
  (rest_smooth hx).add ((H.coef_smooth hx).neg.smul contDiffAt_const)

lemma reduce : Positive (lower B) d := by
  refine ⟨fun t x y => H.symm t _ _,?_,?_,?_,?_⟩
  · intro t x y z
    have hs : project B t (x+y) = project B t x + project B t y := by
      unfold project coef
      rw [rest_add,H.add,add_div,neg_add,add_smul]
      abel
    rw [lower,hs,H.add]
    rfl
  · intro t r x y
    have hs : project B t (r • x) = r • project B t x := by
      rw [project,H.coef_scale,rest_scale,project,smul_add,smul_smul,mul_neg]
    rw [lower,hs,H.scale]
    rfl
  · intro x hx
    apply H.pos
    intro h
    apply hx
    funext i
    simpa [project,rest,head] using congrFun h i.succ
  · intro x y hx hy
    exact H.smooth _ _ (H.project_smooth hx) (H.project_smooth hy)

lemma eliminate {t : D} (ht : 0 < lead B t) (x : Vec (m+1)) :
    B t x x = first B t x ^ 2 + lower B t (drop x) (drop x) := by
  have hh : B t (rest (drop x)) (head m) = coef B t (drop x) * lead B t :=
    (div_mul_cancel₀ _ ht.ne').symm
  have hv := congrArg₂ (B t) (split_vec x) (split_vec x)
  rw [hv,first,lower,project,mul_pow,Real.sq_sqrt ht.le]
  have hr (a b c) : B t a (b+c) = B t a b + B t a c := by
    rw [H.symm,H.add,H.symm t b,H.symm t c]
  have hs (a : Vec (m+1)) (b : ℝ) (c : Vec (m+1)) : B t a (b • c) = b * B t a c := by
    rw [H.symm,H.scale,H.symm t c]
  simp only [H.add,hr,H.scale,hs,H.symm t (head m) (rest (drop x)),hh,
    show B t (head m) (head m) = lead B t from rfl]
  ring

end Positive

end Polygon.Transfer.NormalForm.Sectors.Gram

