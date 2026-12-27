import Polygon.CapacityWeakExpansion
import Polygon.BridgeGroundLipschitz
import Polygon.SpectralGrowth

/-! # Finite spectral blocks of the limiting basis -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Tail.Physical CornerRate.Kernel MeasureTheory
open scoped RealInnerProductSpace

def modeBlock (R : Body) (j : ℕ) : Finset ℕ :=
  (Finset.range (cutoff R j)).filter fun k => eigen R k = eigen R j

@[simp] lemma modeBlock_mem (R : Body) (j k : ℕ) :
    k ∈ modeBlock R j ↔ eigen R k = eigen R j := by
  rw [modeBlock,Finset.mem_filter,Finset.mem_range,cutoff_iff]
  exact and_iff_right_of_imp fun e => e.le

lemma modeBlock_zero (R : Body) : modeBlock R 0 = {0} := by
  ext i
  rw [modeBlock_mem,Finset.mem_singleton]
  refine ⟨fun he => ?_,by rintro rfl; rfl⟩
  by_contra h
  exact ((first_gap R).trans_le (eigen_ordered R (Nat.one_le_iff_ne_zero.mpr h))).ne he.symm

structure LimitModes (R : Body) where
  z : ℕ → Strict.Pair
  mem : ∀ j, z j ∈ Strict.H0 R
  weak : ∀ j, Strict.Weak R (z j) (eigen R j)
  orth : Orthonormal ℝ (fun j => (z j).1)

namespace LimitModes
variable {R : Body} (M : LimitModes R)

def c (j k : ℕ) := ⟪e R k,(M.z j).1⟫

lemma expands (j : ℕ) :
    (M.z j).1 = ∑ k ∈ modeBlock R j, M.c j k • e R k :=
  weak_expansion (M.mem j) (M.weak j) _ (modeBlock_mem R j)

lemma ground : (M.z 0).1 = M.c 0 0 • e R 0 := by
  simpa only [modeBlock_zero,Finset.sum_singleton] using M.expands 0

lemma sign : M.c 0 0 ^ 2 = 1 := by
  have h : ‖(M.z 0).1‖ ^ 2 = 1 := by rw [show ‖(M.z 0).1‖ = 1 from M.orth.norm_eq_one 0,one_pow]
  rwa [M.ground,norm_smul,(on_mass R).norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs] at h

def rep (j : ℕ) (x : Plane) := ∑ k ∈ modeBlock R j, M.c j k * pointMode R k x

lemma rep_continuous (j : ℕ) : Continuous (M.rep j) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (pointMode_continuous R k)

lemma rep_ae (j : ℕ) : ⇑(M.z j).1 =ᵐ[volume] M.rep j := by
  rw [M.expands]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have he (k : ℕ) : ⇑(M.c j k • e R k) =ᵐ[volume]
      (fun x => M.c j k * pointMode R k x) := by
    filter_upwards [Lp.coeFn_smul (M.c j k) (e R k),pointMode_ae R k] with x hx hy
    exact hx.trans (congrArg (M.c j k * ·) hy.symm)
  filter_upwards [ae_all_iff.mpr he] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hx k

end LimitModes
end Polygon.Capacity.Dirichlet
