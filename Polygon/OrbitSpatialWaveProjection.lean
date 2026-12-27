import Polygon.OrbitHexWaveSommerfeldPair
import Polygon.OrbitHexWaveGroup

/-! # Uniform sine and cosine bounds on arbitrary finite spectral projections -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology Tail
open scoped InnerProductSpace
variable {K : Body} {T t : ℝ}

def coeff (K : Body) (i : ℕ) (v : Mass K) := ⟪basis K i,v⟫_ℂ

def fiber (w t : ℝ) := sin (t*w) / w

lemma pos (K : Body) (i : ℕ) : 0 < speed K i :=
  Real.sqrt_pos.mpr (Capacity.eigen_pos K i)

lemma fiber_bound {w : ℝ} (hw : 0 < w) (ht : 0 ≤ t) : |fiber w t| ≤ t := by
  rw [fiber,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  simpa only [abs_of_nonneg (mul_nonneg ht hw.le)] using (Real.abs_sin_le_abs : |sin (t*w)| ≤ |t*w|)

lemma finite_bound (s : Finset ℕ) (c : ℕ → ℂ) (ht : 0 ≤ T)
    (hc : ∀ i, ‖c i‖ ≤ T) (v : Mass K) :
    ‖∑ i ∈ s, (c i * coeff K i v) • basis K i‖ ≤ T * ‖v‖ := by
  let f := (↑s : Set ℕ).indicator c
  have hf (i : ℕ) : ‖f i‖ ≤ T := by
    by_cases hi : i ∈ s
    · simpa [f,hi] using hc i
    simpa [f,hi] using ht
  obtain ⟨A,hA⟩ := diagonal_exists (basis K) f T ht hf
  have hu : ‖A‖ ≤ T := diagonal_norm (basis K) _ ht fun i => ⟨_,hA i,hf i⟩
  have he : (∑ i ∈ s, (c i * coeff K i v) • basis K i) = A v := by
    rw [← ((basis K).hasSum_repr (A v)).tsum_eq,tsum_eq_sum (s:=s)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [HilbertBasis.repr_apply_apply,Window.diagonal_coord _ hA]
      simp [f,hi,coeff]
    intro i hi
    rw [HilbertBasis.repr_apply_apply,Window.diagonal_coord _ hA]
    simp [f,hi]
  rw [he]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

end Polygon.Hexagon.Packet.Spectral.Evolution
