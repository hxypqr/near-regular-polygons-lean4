import Polygon.OrbitHexWaveSommerfeldSquare

/-! Two diagonal slices separated by an arbitrary bounded mask. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type} {M : ℝ} {d : ι → ℂ}

def weights (b : HilbertBasis ι ℂ E) (d : ι → ℂ) (B : Operators E) (p : ι × ι) :=
  ‖d p.1‖^4 * ‖⟪b p.2,B (b p.1)⟫_ℂ‖^2

lemma weight_sum (b : HilbertBasis ι ℂ E) (B : Operators E)
    (hd : Budget M (fun i => ‖d i‖^4)) :
    Budget (‖B‖^2*M) (weights b d B) := by
  have hp (p) : 0 ≤ weights b d B p := by unfold weights; positivity
  have hr : Budget (‖B‖^2*M) (fun i => ∑' j, weights b d B (i,j)) := by
    refine (hd.mul (sq_nonneg ‖B‖)).mono (fun _ => tsum_nonneg fun _ => hp _) (fun i => ?_)
    dsimp only [weights]
    rw [tsum_mul_left,parseval,mul_comm]
    have hB := B.le_opNorm (b i)
    rw [b.orthonormal.norm_eq_one,mul_one] at hB
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hB _) (by positivity)
  have hs : Summable (weights b d B) := by
    refine (summable_prod_of_nonneg hp).mpr ⟨fun i => ?_,hr.1⟩
    exact (b.orthonormal.inner_products_summable (B (b i))).mul_left (‖d i‖^4)
  exact ⟨hs,hs.tsum_prod.le.trans hr.2⟩

variable [CompleteSpace E]

lemma diagonal_coord (b : HilbertBasis ι ℂ E) {T : Operators E}
    (hT : ∀ i, T (b i) = d i • b i) (i : ι) (x : E) :
    ⟪b i,T x⟫_ℂ = d i * ⟪b i,x⟫_ℂ := by
  have hu := b.tsum_inner_mul_inner (adjoint T (b i)) x
  simp only [adjoint_inner_left,hT,inner_smul_right] at hu
  rw [← hu,tsum_eq_single i]
  · simp [inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
  intro j hj
  rw [b.orthonormal.2 (Ne.symm hj),mul_zero,zero_mul]

theorem pair_sum (b : HilbertBasis ι ℂ E) {T : Operators E}
    (hT : ∀ i, T (b i) = d i • b i) (B : Operators E)
    (hd : Budget M (fun i => ‖d i‖^4)) :
    Budget (‖B‖^2*M) (fun i => ‖(T*B*T) (b i)‖^2) := by
  have h₁ := weight_sum b B hd
  have h₂ := weight_sum b (adjoint B) hd
  rw [adjoint.norm_map] at h₂
  have hs : Budget (‖B‖^2*M) (fun p : ι × ι => weights b d (adjoint B) p.swap) :=
    ⟨h₂.1.prod_symm,((Equiv.prodComm ι ι).tsum_eq _).le.trans h₂.2⟩
  have hw := (h₁.add hs).mul (show 0 ≤ (1:ℝ)/2 by norm_num)
  rw [show (1:ℝ)/2 * (‖B‖^2*M + ‖B‖^2*M) = ‖B‖^2*M by ring] at hw
  let f (p : ι × ι) := ‖⟪b p.2,(T*B*T) (b p.1)⟫_ℂ‖^2
  have hf : Budget (‖B‖^2*M) f := by
    refine hw.mono (fun _ => sq_nonneg _) ?_
    rintro ⟨i,j⟩
    change ‖⟪b j,T (B (T (b i)))⟫_ℂ‖^2 ≤ _
    rw [diagonal_coord b hT,hT,map_smul,inner_smul_right]
    simp only [weights,Prod.swap_prod_mk,adjoint_inner_right,norm_mul,mul_pow]
    rw [norm_inner_symm (B (b i)) (b j)]
    have h := mul_nonneg (sq_nonneg (‖d i‖^2-‖d j‖^2)) (sq_nonneg ‖⟪b j,B (b i)⟫_ℂ‖)
    linarith only [h]
  have hu : Budget (‖B‖^2*M) (fun i => ∑' j, f (i,j)) :=
    ⟨hf.1.prod,hf.1.tsum_prod.ge.trans hf.2⟩
  dsimp only [f] at hu
  simp_rw [parseval] at hu
  exact hu

end Polygon.Hexagon.Packet.Spectral.Window

