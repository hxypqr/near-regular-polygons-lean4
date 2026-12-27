import Polygon.CapacityModeBlock
import Polygon.CapacityRotation

/-! # Orthogonal changes of coordinates in each finite spectral block -/
noncomputable section
namespace Polygon.Capacity.Dirichlet.LimitModes
open Tail.Physical MeasureTheory
open scoped RealInnerProductSpace

variable {R : Body} (M : LimitModes R)

theorem dot (i j : ℕ) :
    ∑ k ∈ modeBlock R j, M.c i k * M.c j k = if i = j then 1 else (0:ℝ) := by
  have h : ⟪(M.z i).1,(M.z j).1⟫ = if i = j then 1 else (0:ℝ) :=
    orthonormal_iff_ite.mp M.orth i j
  rw [M.expands j,inner_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
  rw [real_inner_smul_right,real_inner_comm]
  exact mul_comm _ _

theorem row_dot (i j : ℕ) :
    ∑ k ∈ modeBlock R j, (M.c i k / M.c 0 0) * (M.c j k / M.c 0 0) =
      if i = j then 1 else (0:ℝ) := by
  simp_rw [div_mul_div_comm,← sq,M.sign,div_one]
  exact M.dot i j

variable {Y : Type*} [MeasurableSpace Y]

def rotate (g : ℕ → Y → ℝ) (j : ℕ) (x : Y) :=
  ∑ k ∈ modeBlock R j, (M.c j k / M.c 0 0) * g k x

theorem rotates {g : ℕ → Y → ℝ} (hg : ∀ j, Measurable (g j)) :
    Rotates (eigen R) g (M.rotate g) := by
  refine ⟨fun j => Finset.measurable_fun_sum _ (fun k _ => measurable_const.mul (hg k)),?_⟩
  intro Λ I hI
  have hi (j : I) : modeBlock R j = I := by
    ext k
    rw [modeBlock_mem,hI,(hI j).mp j.property]
  let rows (i : I) : EuclideanSpace ℝ I :=
    WithLp.toLp 2 (fun k : I => M.c i k / M.c 0 0)
  have ho : Orthonormal ℝ rows := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply,rows]
    have h := M.row_dot i j
    rw [hi j,← Finset.sum_attach] at h
    simpa only [Finset.attach_eq_univ,Subtype.val_inj] using h
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := I)).symm
  let b := OrthonormalBasis.mk ho hs.ge
  refine ⟨b.repr,fun x => ?_⟩
  ext i
  rw [OrthonormalBasis.repr_apply_apply]
  rw [show ⇑b = rows from OrthonormalBasis.coe_mk ho hs.ge]
  change M.rotate g i x = ⟪rows i,vector I g x⟫
  rw [rotate,hi i,← Finset.sum_attach,PiLp.inner_apply]
  simp only [rows,vector,Finset.attach_eq_univ,Real.inner_apply]

end Polygon.Capacity.Dirichlet.LimitModes
