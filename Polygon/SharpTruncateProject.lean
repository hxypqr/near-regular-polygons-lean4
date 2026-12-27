import Polygon.SharpTruncateKyFan
import Polygon.SharpTruncateLocal
import Polygon.CapacitySupported
import Polygon.CapacityExistence
import Polygon.CapacityExterior

/-! # Harmonic projection against the actual truncated body

Choose energy bases once. The scalar eigenmodes on the outer body are
fixed while the inner body varies. -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set
variable {P K : Body} (D : Basis P P P) (h : K.pts ⊆ P.pts)

def compare (D : Basis P P P) (h : K.pts ⊆ P.pts) : Capacity.Pair Strict.Scalar (space P) (eigen P) (eigen K) :=
  D.modes.pair (Classical.choice (basis h)).modes (domain_mono P h)

def mode (D : Basis P P P) (j : ℕ) := eigen P j • D.modes.solve (D.modes.u j)

lemma mode_scalar (j : ℕ) : inclusion P (mode D j) = D.modes.u j := by
  rw [mode,map_smul,D.modes.solve_eigen,smul_inv_smul₀ (eigen_pos _ _).ne']

theorem mode_weak (j : ℕ) : Strict.Weak P (realize P (mode D j)) (eigen P j) := by
  intro z hz
  obtain ⟨w,rfl⟩ := represent (A:=P) (Subset.refl _) hz
  change ⟪mode D j,w⟫ = _ * ⟪inclusion P (mode D j),inclusion P w⟫
  rw [mode_scalar]
  exact (real_inner_smul_left (D.modes.solve (D.modes.u j)) w (eigen P j)).trans
    (congrArg (eigen P j * ·) (D.modes.weak _ _ (show w ∈ domain P P from hz)))

lemma mode_norm (j : ℕ) : ‖(realize P (mode D j)).1‖ = 1 := by
  change ‖inclusion P _‖ = 1
  rw [mode_scalar,D.modes.orthonormal.norm_eq_one]

theorem proj_le {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : ℕ → ℝ}
    (W : Capacity.Pair H V x y) (j : ℕ) (w : V) (hw : W.outerMode j - w ∈ W.K) :
    W.energy j ≤ ‖w‖^2 := by
  have hv : W.outerMode j - W.missing j ∈ W.K := by
    rw [Capacity.Pair.outerMode,Capacity.Pair.missing,smul_sub,sub_sub_cancel]
    exact W.K.smul_mem _ (W.k_mem _)
  have hu : w - W.missing j ∈ W.K := by
    rw [show w - W.missing j = (W.outerMode j - W.missing j) - (W.outerMode j - w) by abel]
    exact W.K.sub_mem hv hw
  have ht := sq_nonneg ‖w - W.missing j‖
  rw [norm_sub_sq_real,real_inner_comm (W.missing j)] at ht
  have hn := W.missing_orthogonal j hu
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hn
  change ‖W.missing j‖^2 ≤ ‖w‖^2
  linarith only [ht,hn]

theorem capacity_le (j : ℕ) (w : space P) (hw : mode D j - w ∈ domain P K) :
    (compare D h).energy j ≤ ‖w‖^2 :=
  proj_le (compare D h) j w hw

theorem capacity_cut (j : ℕ) {f : Plane → ℝ} (hf : Trials.Smooth f) (M : Multiplier f)
    (he : ∀ x ∈ interior P.pts, x ∉ K.pts → f x = 1) :
    (compare D h).energy j ≤ eigen P j * ‖M.scalar (D.modes.u j)‖^2 +
      ‖M.deriv (D.modes.u j)‖^2 := by
  let w := mode D j
  let z := realize P w
  have hz : z ∈ Strict.H0 P := pair_mem w
  have hs : z.1 = D.modes.u j := mode_scalar D j
  have hu : inclusion P (M.mult hf P w) = M.scalar z.1 :=
    congrArg Prod.fst (M.mult_pair hf w)
  have hk : w - M.mult hf P w ∈ domain P K := by
    refine supported h _ ?_
    rw [map_sub,hu]
    change ∀ᵐ p ∂volume, p ∉ K.pts → (z.1 - M.scalar z.1) p = 0
    filter_upwards [Strict.vanish hz,M.scalar_eq z.1,Lp.coeFn_sub z.1 (M.scalar z.1)]
      with x hx hm hs' ho
    rw [hs',Pi.sub_apply,hm]
    by_cases hi : x ∈ interior P.pts
    · rw [he x hi ho,one_mul,sub_self]
    rw [hx hi,mul_zero,sub_self]
  have heq := localized_energy M hf hz (mode_weak D j)
  rw [hs] at heq
  exact (capacity_le D h j _ hk).trans_eq heq

theorem shift (n : ℕ) :
    (eigen P n)⁻¹ - (eigen K n)⁻¹ ≤
      ∑ j ∈ Finset.range (n+1), (compare D h).energy j / (eigen P j)^2 :=
  inv_shift (compare D h) (eigen_pos K) (eigen_ordered K) (eigen_pos P)
    (fun j => eigen_mono h j (Trials.exists_admissible _ _)) n

end Polygon.Sharp.Truncate

