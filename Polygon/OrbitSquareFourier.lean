import Polygon.OrbitSquareSystem

/-! # Fourier expansion in the energy topology

The square sines are mass-normalized. Dividing by the square root
of the frequency gives a Hilbert basis for the energy inner product.
All series here converge in that stronger topology. -/
noncomputable section
namespace Polygon.Square
open Real Submodule
open scoped RealInnerProductSpace

def level (k : Mode) := Frequency (k.1+1) (k.2+1)
lemma level_pos (k : Mode) : 0 < level k := by
  unfold level Frequency energy
  positivity

namespace System
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

variable (D : System R B I)

def sine (k : Mode) := D.mode (k.1+1) (k.2+1)
def normSine (k : Mode) := (√(level k))⁻¹ • D.sine k

lemma sine_weak (k : Mode) (v : E) :
    ⟪D.sine k,v⟫ = level k * ⟪I (D.sine k),I v⟫ :=
  D.weak _ _ _

lemma sine_pair (k l : Mode) :
    ⟪I (D.sine k),I (D.sine l)⟫ = if k = l then 1 else 0 := by
  unfold sine
  rw [D.ortho (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)]
  simp [Prod.ext_iff]

lemma normSine_pair : Orthonormal ℝ D.normSine := by
  apply orthonormal_iff_ite.mpr
  intro k l
  unfold normSine
  rw [real_inner_smul_left, real_inner_smul_right, D.sine_weak, D.sine_pair]
  split
  · subst l
    rw [mul_one, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (level_pos _).le,
      inv_mul_cancel₀ (level_pos _).ne']
  · simp

lemma normSine_dense : (span ℝ (Set.range D.normSine))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro v hv
  apply D.complete
  rintro (_|m) (_|n) hm hn
  · omega
  · omega
  · omega
  let k : Mode := (m,n)
  have h := (mem_orthogonal _ _).mp hv (D.normSine k) (subset_span (Set.mem_range_self k))
  rw [normSine, real_inner_smul_left, D.sine_weak] at h
  rw [real_inner_comm]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (inv_ne_zero (Real.sqrt_pos.mpr (level_pos k)).ne'))).resolve_left (level_pos k).ne'

variable [CompleteSpace E]

def sineBasis : HilbertBasis Mode ℝ E :=
  HilbertBasis.mkOfOrthogonalEqBot D.normSine_pair D.normSine_dense

lemma sineBasis_apply (k : Mode) : D.sineBasis k = D.normSine k := by
  rw [sineBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem expansion (v : E) :
    HasSum (fun k => ⟪I (D.sine k),I v⟫ • D.sine k) v := by
  apply (D.sineBasis.hasSum_repr v).congr_fun
  intro k
  rw [HilbertBasis.repr_apply_apply, D.sineBasis_apply, normSine, real_inner_smul_left,
    D.sine_weak, smul_smul]
  congr 1
  rw [show ∀ a b c : ℝ, a * (b * c) * a = a * a * b * c by intros; ring,
    ← mul_inv, Real.mul_self_sqrt (level_pos _).le, inv_mul_cancel₀ (level_pos _).ne', one_mul]

end System
end Polygon.Square
