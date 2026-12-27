import Polygon.CapacityStrictGradient

/-! Pass from actual weak eigenpairs to the Hilbert basis used by
the inverse-operator argument. Only scalar completeness must be
verified. The eigenpairs here are normalized in Dirichlet energy. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set
open scoped RealInnerProductSpace

structure Eigenpairs (P K : Body) where
  z : ℕ → Strict.Pair
  mem : ∀ j, z j ∈ Strict.H0 P
  weak : ∀ j, Strict.Weak P (z j) (eigen K j)
  orthonormal : Orthonormal ℝ (fun j => (z j).2)
  total : ∀ w ∈ Strict.H0 P, (∀ j, ⟪(z j).1,w.1⟫ = 0) → w.1 = 0

variable {A P K : Body} (B : Eigenpairs P K) (hP : P.pts ⊆ A.pts)

lemma total_basis {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (v : ℕ → X) (ho : Orthonormal ℝ v)
    (ht : ∀ w : X, (∀ j, ⟪v j,w⟫ = 0) → w = 0) :
    ∃ b : HilbertBasis ℕ ℝ X, (⇑b : ℕ → X) = v := by
  have h : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    have he := ht w (fun j => Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self j)) hw)
    rw [he]
    exact zero_mem _
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot ho h,HilbertBasis.coe_mkOfOrthogonalEqBot ho h⟩

include B hP in
theorem Eigenpairs.basis : Nonempty (Basis A P K) := by
  have hl (j : ℕ) : ∃ v : domain A P, realize A v.val = B.z j := by
    obtain ⟨w,hw⟩ := represent hP (B.mem j)
    have hh : w ∈ domain A P := by
      change realize A w ∈ Strict.H0 P
      rw [hw]
      exact B.mem j
    exact ⟨⟨w,hh⟩,hw⟩
  choose v hv using hl
  have ho : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr ?_
    intro i j
    have h := orthonormal_iff_ite.mp B.orthonormal i j
    rw [← hv i,← hv j] at h
    exact h
  have ht : ∀ w, (∀ j, ⟪v j,w⟫ = 0) → w = 0 := by
    intro w hw
    have hm : realize A w.val ∈ Strict.H0 P := w.property
    have hz : (realize A w.val).1 = 0 := by
      apply B.total _ hm
      intro j
      have hg := B.weak j _ hm
      have hh := hw j
      have he : ⟪(B.z j).2,(realize A w.val).2⟫ = 0 := by rw [← hv j]; exact hh
      rw [he] at hg
      exact (mul_eq_zero.mp hg.symm).resolve_left (eigen_pos K j).ne'
    exact Subtype.ext (Subtype.ext (gradient_zero hm hz))
  letI : InnerProductSpace ℝ (space A) := Submodule.innerProductSpace (space A)
  letI : InnerProductSpace ℝ (domain A P) := Submodule.innerProductSpace (domain A P)
  obtain ⟨b,hb⟩ := @total_basis (domain A P) _
    (Submodule.innerProductSpace (domain A P)) (domainComplete A P) v ho ht
  refine ⟨⟨hP,b,?_⟩⟩
  intro j z hz
  have hh := B.weak j z ((Strict.tests P).le_topologicalClosure hz)
  rw [← hv j] at hh
  have he : ∀ w : domain A P, w = v j →
      ⟪w.val.val,z.2⟫ = eigen K j * ⟪inclusion A w.val,z.1⟫ := by
    intro w hw
    subst w
    exact hh
  exact he _ (congrFun hb j)

end Polygon.Capacity.Dirichlet
