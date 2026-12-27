import Polygon.OrbitDegree
import Polygon.OrbitMarkDimension

/-! # Linear coordinates on the actual square slice

In axes along the reference diagonals, decompose the displacement into
a symmetric two-by-two matrix and a vector with alternating signs.
Their five coefficients are denoted s, b, z, u, v respectively. These
linear coordinates are used only for the representation and its rank.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad
open OrbitMark Real Module DihedralGroup
open scoped RealInnerProductSpace

abbrev Params := Fin 5 → ℝ
abbrev Slice := ↥(space 4)

def entries (t : Params) : Fin 4 → Plane :=
  ![!₂[t 0 + t 1 + t 3, t 2 + t 4],
    !₂[t 2 - t 3, t 0 - t 1 - t 4],
    !₂[-t 0 - t 1 + t 3, -t 2 + t 4],
    !₂[-t 2 - t 3, -t 0 + t 1 - t 4]]

private lemma v0 : vertex 4 0 = !₂[radius 4, 0] := by
  simp [vertex_coords,OrbitMark.angle]

private lemma a1 : OrbitMark.angle (1 : Fin 4) = π/2 := by norm_num [OrbitMark.angle]; ring
private lemma a2 : OrbitMark.angle (2 : Fin 4) = π := by norm_num [OrbitMark.angle]; ring

private lemma v1 : vertex 4 1 = !₂[0, radius 4] := by
  simp [vertex_coords,a1]

private lemma v2 : vertex 4 2 = !₂[-radius 4, 0] := by
  simp [vertex_coords,a2]

private lemma v3 : vertex 4 3 = !₂[0, -radius 4] := by
  have e : OrbitMark.angle (3 : Fin 4) = π/2 + π := by norm_num [OrbitMark.angle]; ring
  simp [vertex_coords,e,cos_add_pi,sin_add_pi]

def mark : Params →ₗ[ℝ] Slice where
  toFun t := ⟨WithLp.toLp 2 (entries t),by
    change (∑ i : Fin 4, entries t i) = 0
    rw [Fin.sum_univ_four]
    ext j
    fin_cases j <;> simp [entries] <;> ring,by
    change (∑ i : Fin 4, ⟪J (vertex 4 i), entries t i⟫) = 0
    rw [Fin.sum_univ_four,v0,v1,v2,v3]
    simp [entries,J,Selection.turn,PiLp.inner_apply,Fin.sum_univ_two]
    ring⟩
  map_add' t t' := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change entries (t+t') i = entries t i + entries t' i
    ext j
    fin_cases i <;> fin_cases j <;> simp [entries] <;> ring
  map_smul' a t := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change entries (a • t) i = a • entries t i
    ext j
    fin_cases i <;> fin_cases j <;> simp [entries] <;> ring

theorem mark_injective : Function.Injective mark := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro t ht
  have he (i : Fin 4) (j : Fin 2) : entries t i j = 0 := by
    change (mark t).val i j = 0
    rw [ht]
    rfl
  have h₁ := he 0 0
  have h₂ := he 0 1
  have h₃ := he 1 1
  have h₄ := he 2 0
  have h₅ := he 2 1
  simp [entries] at h₁ h₂ h₃ h₄ h₅
  funext i
  fin_cases i <;> simp <;> linarith

def chart : Params ≃ₗ[ℝ] Slice :=
  LinearEquiv.ofBijective mark ⟨mark_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [dimension (by decide : 3 ≤ 4),finrank_pi,Fintype.card_fin])).mp mark_injective⟩

def flipU (t : Params) : Params := ![t 0,t 1,-t 2,-t 3,t 4]
def flipV (t : Params) : Params := ![t 0,t 1,-t 2,t 3,-t 4]
def exchange (t : Params) : Params := ![t 0,-t 1,t 2,t 4,t 3]

private lemma chart_action (g : DihedralGroup 4) (t t' : Params)
    (h : ∀ i : Fin 4, entries t' (perm g i) = ortho g (entries t i)) :
    chart t' = action 4 g (chart t) := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  obtain ⟨j,rfl⟩ := (perm g).surjective i
  change (mark t').val (perm g j) = (act g (mark t)).val (perm g j)
  rw [act_apply]
  exact h j

set_option maxHeartbeats 700000

theorem chart_flipU (t : Params) : chart (flipU t) = action 4 (sr 2) (chart t) := by
  apply chart_action
  intro i
  have ho (w : Plane) : ortho (sr (2 : ZMod 4)) w = !₂[-w 0,w 1] := by
    change reflection (shift (2 : Fin 4) w) = _
    simp [shift,OrbitMark.rotation_apply,rot_apply,a2,OrbitMark.reflection_apply]
  rw [ho]
  change entries (flipU t) (-(2+i)) = _
  rw [show -(2+i) = (![2,1,0,3] : Fin 4 → Fin 4) i by fin_cases i <;> rfl]
  ext j
  fin_cases i <;> fin_cases j <;> simp [entries,flipU] <;> ring

theorem chart_flipV (t : Params) : chart (flipV t) = action 4 (sr 0) (chart t) := by
  apply chart_action
  intro i
  have ho (w : Plane) : ortho (sr (0 : ZMod 4)) w = !₂[w 0,-w 1] := by
    change reflection (shift (0 : Fin 4) w) = _
    simp [shift,OrbitMark.rotation_apply,rot_apply,OrbitMark.angle,OrbitMark.reflection_apply]
  rw [ho]
  change entries (flipV t) (-(0+i)) = _
  rw [show -(0+i) = (![0,3,2,1] : Fin 4 → Fin 4) i by fin_cases i <;> rfl]
  ext j
  fin_cases i <;> fin_cases j <;> simp [entries,flipV] <;> ring

theorem chart_exchange (t : Params) : chart (exchange t) = action 4 (sr 1) (chart t) := by
  apply chart_action
  intro i
  have ho (w : Plane) : ortho (sr (1 : ZMod 4)) w = !₂[-w 1,-w 0] := by
    change reflection (shift (1 : Fin 4) w) = _
    simp [shift,OrbitMark.rotation_apply,rot_apply,a1,J,Selection.turn,OrbitMark.reflection_apply]
  rw [ho]
  change entries (exchange t) (-(1+i)) = _
  rw [show -(1+i) = (![3,2,1,0] : Fin 4 → Fin 4) i by fin_cases i <;> rfl]
  ext j
  fin_cases i <;> fin_cases j <;> simp [entries,exchange] <;> ring

end OrbitFactor.Quad
end Polygon
