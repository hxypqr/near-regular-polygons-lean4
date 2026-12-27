import Polygon.CapacityPair

/-! Riesz construction of the weak inverses from a Hilbert eigenbasis
on each Dirichlet space. Normalization in the energy space is convenient
because the resolvent expansion becomes Parseval's formula. -/
noncomputable section
namespace Polygon.Capacity
open Filter Finset Real
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Modes (ι : V →L[ℝ] H) (x : ℕ → ℝ) where
  space : Submodule ℝ V
  complete : CompleteSpace space
  basis : HilbertBasis ℕ ℝ space
  positive : ∀ j, 0 < x j
  equation : ∀ j, ∀ v : space, ⟪basis j,v⟫ = x j * ⟪ι (basis j),ι v⟫

namespace Modes
variable {ι : V →L[ℝ] H} {x y : ℕ → ℝ} (D : Modes ι x)

def inc := ι.comp D.space.subtypeL

def u (j : ℕ) := √(x j) • D.inc (D.basis j)

lemma inverse_equation (j : ℕ) (v : D.space) :
    ⟪D.inc (D.basis j),D.inc v⟫ = (x j)⁻¹ * ⟪D.basis j,v⟫ := by
  rw [D.equation, inv_mul_cancel_left₀ (D.positive j).ne']
  rfl

theorem orthonormal : Orthonormal ℝ D.u := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [u,u,real_inner_smul_left,real_inner_smul_right,D.inverse_equation,
    orthonormal_iff_ite.mp D.basis.orthonormal]
  split_ifs with h
  · subst j
    rw [← mul_assoc,mul_self_sqrt (D.positive i).le,mul_one,mul_inv_cancel₀ (D.positive i).ne']
  · simp

variable [CompleteSpace H]
attribute [local instance] complete

def solve : H →L[ℝ] V := D.space.subtypeL.comp D.inc.adjoint

lemma solve_mem (f : H) : D.solve f ∈ D.space := (D.inc.adjoint f).property

lemma weak (f : H) (w : V) (hw : w ∈ D.space) : ⟪D.solve f,w⟫ = ⟪f, ι w⟫ :=
  D.inc.adjoint_inner_left (⟨w,hw⟩ : D.space) f

theorem solve_eigen (j : ℕ) : ι (D.solve (D.u j)) = (x j)⁻¹ • D.u j := by
  have he : D.inc.adjoint (D.inc (D.basis j)) = (x j)⁻¹ • D.basis j := by
    apply ext_inner_right ℝ
    intro v
    rw [D.inc.adjoint_inner_left,D.inverse_equation,real_inner_smul_left]
  change D.inc (D.inc.adjoint (D.u j)) = _
  rw [u,map_smul,he,map_smul,map_smul,smul_comm]

theorem expansion (f : H) :
    Tendsto (fun n => ∑ j ∈ range n, (x j)⁻¹ * ⟪D.u j,f⟫^2) atTop
      (𝓝 ⟪f,ι (D.solve f)⟫) := by
  have hp := D.basis.hasSum_inner_mul_inner (D.inc.adjoint f) (D.inc.adjoint f)
  rw [D.inc.adjoint_inner_left] at hp
  change Tendsto _ _ (𝓝 ⟪f,D.inc (D.inc.adjoint f)⟫)
  apply hp.tendsto_sum_nat.congr'
  filter_upwards with n
  apply sum_congr rfl
  intro j _
  rw [D.inc.adjoint_inner_left,D.inc.adjoint_inner_right,
    real_inner_comm (D.inc (D.basis j)) f,u,
    real_inner_smul_left,mul_pow,sq_sqrt (D.positive j).le,
    inv_mul_cancel_left₀ (D.positive j).ne',sq]

/-- Inverse operators, eigenfamilies and the complete spectral expansion
are all generated from the two energy bases. -/
def pair (K : Modes ι y) (h : K.space ≤ D.space) : Pair H V x y where
  Q := D.space
  K := K.space
  nested := h
  embed := ι
  q := D.solve
  k := K.solve
  q_mem := D.solve_mem
  k_mem := K.solve_mem
  q_weak := D.weak
  k_weak := K.weak
  u := D.u
  v := K.u
  ou := D.orthonormal
  ov := K.orthonormal
  outer := D.solve_eigen
  inner_eigen := K.solve_eigen
  expansion := K.expansion

end Modes
end Polygon.Capacity
