import Polygon.OrbitHexWaveOp
import Polygon.TailSimilarity

/-! The holomorphic trace is a bilinear pairing of two Hilbert-Schmidt
operators. On real parameters it equals the actual spectral sum by
similarity to the pulled back generalized eigenbasis. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Tail ContinuousLinearMap
open scoped InnerProductSpace NNReal ComplexConjugate

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real Transfer

variable (R : Body) (b : HilbertBasis ℕ ℂ F) {e : ℕ → E} (he : Orthonormal ℂ e)
  (J : F →L[ℂ] E) (A : Operators F) (B : Operators E) (h : ℝ) (k : ℤ)

def waveHS := leftCLM b (waveOp J A B h k * Ring.inverse (pencil J A B h))
    ((↑((h^2)⁻¹:ℝ):ℂ) • massCLM R he B)

def waveTrace := tracePair (waveHS R b he J A B h k) (waveHS R b he J A B h k)

lemma waveHS_entries (hJ : ∀ i, J (b i) = (invRoot R i:ℂ) • e i) (i j : ℕ) :
    waveHS R b he J A B h k (i,j) =
      ⟪b i,(waveOp J A B h k * contraction J A B h) (b j)⟫_ℂ := by
  change ⟪b i,(waveOp J A B h k * Ring.inverse (pencil J A B h))
    (col b ((↑((h^2)⁻¹:ℝ):ℂ) • massCLM R he B) j)⟫_ℂ = _
  rw [col_smul,col_mass b R he B _ (gram_matrix R J b e hJ B)]
  rfl

theorem waveTrace_real (hJ : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (hu : IsUnit (pencil J A B h)) (hh : 0 < h) (K : Body) (U : F ≃L[ℂ] F)
    (hU : ∀ j, A (U (b j)) = (eigen K j:ℂ) • gramCLM J B (U (b j))) :
    waveTrace R b he J A B h k = Packet.mode K h k := by
  let d := fun j => halfPhase k (compress h (eigen K j))
  have hs : Summable (fun j => ‖d j‖^2) := by
    simp only [d,halfPhase_norm]
    exact squares K hh
  have hd (j : ℕ) : (waveOp J A B h k * contraction J A B h) (U (b j)) =
      d j • U (b j) :=
    waveOp_eigen J A B h hu hh ((first_positive K).trans_le (eigen_ordered K (Nat.zero_le j))) (hU j) k
  exact (trace_of_similarity b U.toContinuousLinearMap U.symm.toContinuousLinearMap _
    _ (waveHS_entries R b he J A B h k hJ) U.symm_apply_apply U.apply_symm_apply hd hs).trans
    (tsum_congr (fun _ => halfPhase_square _ _))

theorem waveHS_norm [Nontrivial F] (ha : ‖A - 1‖ ≤ 1/2) (hb : ‖B - 1‖ ≤ 1/2)
    (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2) :
    ‖waveHS R b he J A B h k‖ ≤
      (4 * ‖massCLM R he‖ / h^2) * Real.exp (5*π*width k) := by
  have hi := (pencil_inverse J h ha hb).2
  have ht := (norm_mul_le (waveOp J A B h k) (Ring.inverse (pencil J A B h))).trans
    (mul_le_mul (waveOp_norm J A B h ha hb hA k) hi (norm_nonneg _) (by positivity))
  have hs : ‖(↑((h^2)⁻¹:ℝ):ℂ) • massCLM R he B‖ ≤
      (h^2)⁻¹ * (‖massCLM R he‖ * 2) := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (((massCLM R he).le_opNorm B).trans
      (mul_le_mul_of_nonneg_left hB (norm_nonneg _))) (by positivity)
  refine (left_bound b _ _).trans ((mul_le_mul ht hs (norm_nonneg _) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

theorem waveTrace_norm [Nontrivial F] (ha : ‖A - 1‖ ≤ 1/2) (hb : ‖B - 1‖ ≤ 1/2)
    (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2) :
    ‖waveTrace R b he J A B h k‖ ≤
      ((4 * ‖massCLM R he‖)^2 / h^4) * Real.exp (10*π*width k) := by
  have hs := waveHS_norm R b he J A B h k ha hb hA hB
  refine (tracePair_bound _ _).trans
    ((mul_le_mul hs hs (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm,← Real.exp_add,show 5*π*width k + 5*π*width k = 10*π*width k by ring]
  exact le_of_eq (by ring)

end Polygon.Hexagon.Packet
