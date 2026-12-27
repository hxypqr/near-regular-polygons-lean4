import Polygon.OrbitSpatialExactIncidence

/-! # The cyclic longitudinal form has exactly two free coordinates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory
variable {k : ℕ}


@[simp] theorem gaps_zero (u : Vector k) : gaps k u 0 = u 0 :=
  anchor_zero _ _

@[simp] theorem gaps_succ (u : Vector k) (i : Fin k) :
    gaps k u i.succ = u i.succ - u i.castSucc := anchor_succ _ _ _

@[simp] theorem offsets_zero (p : Vector k) : offsets k p 0 = p 0 :=
  anchor_zero _ _

@[simp] theorem offsets_succ (p : Vector k) (i : Fin k) :
    offsets k p i.succ = p i.succ - p 0 := anchor_succ _ _ _

def pair (u p : Vector k) := ∑ i, p i * (u i - u (previous i))

theorem difference_sum (u : Vector k) : ∑ i, (u i - u (previous i)) = 0 := by
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  simp_rw [previous_sub]
  exact (Equiv.sum_comp (Equiv.subRight (1:Fin (k+1))) u).symm

theorem paired (u p : Vector k) :
    pair u p = ∑ i : Fin k, offsets k p i.succ * gaps k u i.succ := by
  have he : pair u p = ∑ i, (p i - p 0) * (u i - u (previous i)) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,difference_sum,mul_zero,sub_zero]
    rfl
  rw [he,Fin.sum_univ_succ]
  simp [previous]

theorem left_kernel (u : Vector k) : (∀ p, pair u p = 0) ↔ ∀ i, u i = u 0 := by
  constructor
  · intro h i
    have he (j : Fin k) : gaps k u j.succ = 0 := by
      specialize h ((offsets k).symm (Pi.single j.succ 1))
      rw [paired,LinearEquiv.apply_symm_apply] at h
      simpa [Pi.single_apply] using h
    suffices u = fun _ => u 0 by exact congrFun this i
    apply (gaps k).injective
    ext j
    cases j using Fin.cases with
    | zero => simp
    | succ j => rw [he,gaps_succ,sub_self]
  intro hu p
  simp only [pair,hu,sub_self,mul_zero,Finset.sum_const_zero]

theorem right_kernel (p : Vector k) : (∀ u, pair u p = 0) ↔ ∀ i, p i = p 0 := by
  constructor
  · intro h i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      apply sub_eq_zero.mp
      specialize h ((gaps k).symm (Pi.single i.succ 1))
      rw [paired,LinearEquiv.apply_symm_apply] at h
      simpa [Pi.single_apply] using h
  intro hp u
  simp only [pair,hp,← Finset.mul_sum,difference_sum,mul_zero]

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
