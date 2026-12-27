import Polygon.CapacityMaximum

/-! First variation of the restricted maximum. Earlier weak
eigenvectors make the adjoint defect an admissible variation. -/
noncomputable section
namespace Polygon.Capacity.Maximal
open Metric Filter Set Topology
open scoped RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : E →L[ℝ] H} {n : ℕ} {v : Fin n → E} {w : E}

private lemma derivative_zero {a b : ℝ} (h : ∀ t, 0 ≤ t*a + t^2*b) : a = 0 := by
  have hm : IsLocalMin (fun t => t*a+t^2*b) (0:ℝ) := by
    apply Eventually.of_forall
    intro t
    simpa using h t
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const a).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const b)
  simpa using hm.hasDerivAt_eq_zero hd

theorem Best.restricted (h : Best T v w) {z : E} (hz : Perp v z) :
    ⟪T w,T z⟫ = ‖T w‖^2 * ⟪w,z⟫ := by
  have h₁ : 2*(‖T w‖^2 * ⟪w,z⟫ - ⟪T w,T z⟫) = 0 := by
    apply derivative_zero (b := ‖T w‖^2 * ‖z‖^2 - ‖T z‖^2)
    intro t
    have hh := h.2.2 (w + t • z) (fun i => by
      rw [inner_add_right,real_inner_smul_right,h.1 i,hz i,mul_zero,add_zero])
    rw [map_add,map_smul,norm_add_sq_real,norm_add_sq_real,h.2.1] at hh
    simp only [real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
    linarith only [hh]
  linarith only [h₁]

def Mode (T : E →L[ℝ] H) (w : E) :=
  ∀ z, ⟪T w,T z⟫ = ‖T w‖^2 * ⟪w,z⟫

theorem Best.mode [CompleteSpace E] [CompleteSpace H] (h : Best T v w)
    (hp : ∀ i, Mode T (v i)) : Mode T w := by
  let d := T.adjoint (T w) - ‖T w‖^2 • w
  have hd : Perp v d := by
    intro i
    unfold d
    rw [inner_sub_right,T.adjoint_inner_right,real_inner_smul_right,
      hp i w,h.1 i,mul_zero,mul_zero,sub_zero]
  have hh : ⟪d,d⟫ = 0 := by
    change ⟪T.adjoint (T w) - ‖T w‖^2 • w,d⟫ = 0
    rw [inner_sub_left,T.adjoint_inner_left,real_inner_smul_left,h.restricted hd,sub_self]
  have he := sub_eq_zero.mp (show T.adjoint (T w) - ‖T w‖^2 • w = 0 from inner_self_eq_zero.mp hh)
  intro z
  rw [← T.adjoint_inner_left,he,real_inner_smul_left]

end Polygon.Capacity.Maximal
