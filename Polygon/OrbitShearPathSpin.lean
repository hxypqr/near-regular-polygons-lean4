import Polygon.OrbitShearPathIso

/-! A first-order isometry in the plane is the sum of a translation
and one infinitesimal rotation. This uses distance preservation only. -/
noncomputable section
namespace Polygon.Transfer.Shear.Path
open Real OrbitMark OrbitMark.Closing

def e : Plane := !₂[1,0]
def f : Plane := !₂[0,1]

lemma dot_eq (p q : Plane) :
    inner ℝ p q = p 0*q 0+p 1*q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two,mul_comm]

lemma skew (F : Plane → Plane) (h : ∀ p q, inner ℝ (p-q) (F p-F q) = 0) (p : Plane) :
    F p = (F e 1-F 0 1) • J p + F 0 := by
  have hs (z : Plane) : inner ℝ z (F z-F 0) = 0 := by simpa using h z 0
  have ha (z w : Plane) :
      inner ℝ z (F w-F 0) + inner ℝ w (F z-F 0) = 0 := by
    have hh := h z w
    simp only [inner_sub_left,inner_sub_right] at hh hs ⊢
    linarith [hs z,hs w]
  have h₁ := ha e p
  have h₂ := ha f p
  have h₃ := ha e f
  have h₄ := hs e
  have h₅ := hs f
  simp [dot_eq,e,f] at h₁ h₂ h₃ h₄ h₅
  ext i
  fin_cases i <;> simp [e,J,Selection.turn]
  · nlinarith only [h₁,congrArg (fun z => p 0*z) h₄]
  · linear_combination h₂ - p 0*h₃ - p 1*h₅

variable {n : ℕ} [NeZero n]

def Translation (l : List (Fin n)) : Prop :=
  ∀ p, develop l p = p + develop l 0

def speed (l : List (Fin n)) (p : Plane) : ↥(space n) →ₗ[ℝ] Plane :=
  (fderiv ℝ (fun x : space n => iso x l p) 0).toLinearMap

lemma speed_deriv (hn : 3 ≤ n) (l : List (Fin n)) (p : Plane) (x : space n) :
    HasDerivAt (fun t : ℝ => iso (t • x) l p) (speed l p x) 0 := by
  have h : HasFDerivAt (fun y : space n => iso y l p)
      (fderiv ℝ (fun y : space n => iso y l p) 0) ((0:ℝ) • x) := by
    rw [zero_smul]
    exact ((smooth hn l p).differentiableAt (by norm_num)).hasFDerivAt
  have ht := h.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const x)
  rw [one_smul] at ht
  exact ht

lemma tangent (hn : 3 ≤ n) {l : List (Fin n)} (hl : Translation l) (x : space n)
    (p q : Plane) : inner ℝ (p-q) (speed l p x-speed l q x) = 0 := by
  have hd := ((speed_deriv hn l p x).sub (speed_deriv hn l q x)).norm_sq
  have hz : HasDerivAt (fun t : ℝ => ‖iso (t • x) l p - iso (t • x) l q‖^2) 0 0 := by
    simp only [← dist_eq_norm,IsometryEquiv.dist_eq]
    exact hasDerivAt_const _ _
  have h := hd.unique hz
  simp only [Pi.sub_apply,zero_smul,iso_base] at h
  rw [hl p,hl q,add_sub_add_right_eq_sub] at h
  linarith

def spin (l : List (Fin n)) : ↥(space n) →ₗ[ℝ] ℝ where
  toFun x := speed l e x 1 - speed l 0 x 1
  map_add' x y := by simp; ring
  map_smul' a x := by simp; ring

def atom (l : List (Fin n)) : Segment ↥(space n) := ⟨develop l 0,spin l,speed l 0⟩

theorem develops (hn : 3 ≤ n) {l : List (Fin n)} (h : Translation l) (x : space n) :
    Develops x (atom l) (fun t => iso (t • x) l) := by
  apply Develops.of_fixed
  · intro p
    rw [zero_smul,iso_base]
    exact h p
  intro p
  have hd := speed_deriv hn l p x
  have hs := skew (fun z => speed l z x) (tangent hn h x) p
  exact hs ▸ hd

end Polygon.Transfer.Shear.Path
