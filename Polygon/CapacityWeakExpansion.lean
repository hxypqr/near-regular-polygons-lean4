import Polygon.CornerRateKernelWeak
import Polygon.StrictRayleigh
import Polygon.Simplicity

/-! # Expansion of an arbitrary weak eigenfunction in the fixed basis -/
noncomputable section
namespace Polygon.Tail.Physical
open Capacity.Dirichlet Real
open scoped RealInnerProductSpace

variable {K : Body} {z : Strict.Pair} {μ : ℝ}

lemma recover (hz : z ∈ Strict.H0 K) : ∃ v : H K, realize K v.val = z := by
  obtain ⟨w,hw⟩ := represent (A := K) (Set.Subset.refl _) hz
  exact ⟨⟨w,show realize K w ∈ Strict.H0 K from hw.symm ▸ hz⟩,hw⟩

private lemma scale {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) {m : ℝ} (hm : 0 ≤ m) :
    (m * ⟪x,y⟫) • x = ⟪√m • x,y⟫ • (√m • x) := by
  rw [real_inner_smul_left,smul_smul,mul_right_comm,Real.mul_self_sqrt hm]

lemma expand_mass (v : H K) :
    HasSum (fun i => ⟪e K i,embed K v⟫ • e K i) (embed K v) := by
  refine ((embed K).hasSum ((b K).hasSum_repr v)).congr_fun fun i => ?_
  rw [HilbertBasis.repr_apply_apply,weak,map_smul,e]
  first | exact scale _ _ (eigen_nonneg K i) | exact (scale _ _ (eigen_nonneg K i)).symm

lemma weak_other (hz : z ∈ Strict.H0 K) (hw : Strict.Weak K z μ) {i : ℕ}
    (hi : eigen K i ≠ μ) : ⟪e K i,z.1⟫ = 0 := by
  obtain ⟨v,rfl⟩ := recover hz
  have h : ⟪v,b K i⟫ = μ * ⟪embed K v,embed K (b K i)⟫ :=
    hw (realize K (b K i).val) (b K i).property
  rw [real_inner_comm (b K i) v,real_inner_comm (embed K (b K i)) (embed K v),weak] at h
  have he := (mul_eq_zero.mp (show (eigen K i - μ) * ⟪embed K (b K i),embed K v⟫ = 0 by
    rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hi)
  change ⟪e K i,embed K v⟫ = 0
  rw [e,real_inner_smul_left,he,mul_zero]

theorem weak_expansion (hz : z ∈ Strict.H0 K) (hw : Strict.Weak K z μ)
    (I : Finset ℕ) (hI : ∀ i, i ∈ I ↔ eigen K i = μ) :
    z.1 = ∑ i ∈ I, ⟪e K i,z.1⟫ • e K i := by
  have h : HasSum (fun i => ⟪e K i,z.1⟫ • e K i) z.1 := by
    obtain ⟨v,rfl⟩ := recover hz
    exact expand_mass v
  refine h.unique (hasSum_sum_of_ne_finset_zero fun i hi => ?_)
  rw [weak_other hz hw (mt (hI i).mpr hi),zero_smul]

theorem weak_ground (hz : z ∈ Strict.H0 K) (hw : Strict.Weak K z (eigen K 0))
    (hn : ‖z.1‖ = 1) :
    ∃ c : ℝ, c^2 = 1 ∧ z.1 = c • e K 0 := by
  have hi (i : ℕ) : i ∈ ({0} : Finset ℕ) ↔ eigen K i = eigen K 0 := by
    rw [Finset.mem_singleton]
    exact ⟨fun h => by rw [h],fun he => by
      by_contra h
      exact ((first_gap K).trans_le (eigen_ordered K (Nat.one_le_iff_ne_zero.mpr h))).ne he.symm⟩
  have h := weak_expansion hz hw _ hi
  rw [Finset.sum_singleton] at h
  refine ⟨_,?_,h⟩
  have ht := congrArg (fun w => ‖w‖^2) h
  rwa [hn,one_pow,norm_smul,(on_mass K).norm_eq_one,mul_one,
    Real.norm_eq_abs,sq_abs,eq_comm] at ht

end Polygon.Tail.Physical
