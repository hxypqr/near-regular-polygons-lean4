import Polygon.OrbitHexWaveSommerfeldGlobal

/-! Elementary Hilbert-Schmidt estimates for a single pair of time
slices. All bounds are independent of the test basis. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail ContinuousLinearMap
open scoped InnerProductSpace ENNReal

variable {ι κ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Budget (M : ℝ) (f : ι → ℝ) : Prop :=
  Summable f ∧ ∑' i, f i ≤ M

variable {M N : ℝ} {f g : ι → ℝ}

lemma Budget.mono (H : Budget M f) (hg : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ f i) :
    Budget M g := by
  have hu := Summable.of_nonneg_of_le hg h H.1
  exact ⟨hu,(hu.tsum_le_tsum h H.1).trans H.2⟩

lemma Budget.add (H : Budget M f) (G : Budget N g) :
    Budget (M+N) (fun i => f i + g i) := by
  refine ⟨H.1.add G.1,?_⟩
  rw [H.1.tsum_add G.1]
  exact add_le_add H.2 G.2

lemma Budget.mul (H : Budget M f) (h : 0 ≤ N) :
    Budget (N*M) (fun i => N * f i) := by
  refine ⟨H.1.mul_left N,?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left H.2 h

lemma Budget.exchange {t : ι → κ → ℝ} (hp : ∀ i j, 0 ≤ t i j)
    (hi : ∀ i, Summable (t i)) (H : Budget M (fun i => ∑' j, t i j)) :
    Budget M (fun j => ∑' i, t i j) := by
  have hs : Summable (Function.uncurry t) :=
    (summable_prod_of_nonneg (fun p => hp p.1 p.2)).mpr ⟨hi,H.1⟩
  exact ⟨hs.prod_symm.prod,hs.tsum_comm.le.trans H.2⟩

lemma parseval (b : HilbertBasis ι ℂ E) (v : E) :
    ∑' i, ‖⟪b i,v⟫_ℂ‖^2 = ‖v‖^2 := by
  have he := lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (b.repr v)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply] at he
  exact he.symm

variable [CompleteSpace E]

def Square (A : Operators E) (M : ℝ) : Prop :=
  ∀ (ι : Type) (b : HilbertBasis ι ℂ E), Budget M (fun i => ‖A (b i)‖^2)

variable {A B : Operators E}

omit [CompleteSpace E] in
lemma Square.left (H : Square A M) (B : Operators E) :
    Square (B*A) (‖B‖^2*M) := by
  intro ι b
  refine ((H ι b).mul (sq_nonneg ‖B‖)).mono (fun _ => sq_nonneg _) (fun i => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (A (b i))) 2

lemma Square.star (H : Square A M) : Square (adjoint A) M := by
  intro ι b
  let t (i j : ι) := ‖⟪b j,A (b i)⟫_ℂ‖^2
  have he : Budget M (fun i => ∑' j, t i j) := by
    simp_rw [t,parseval]
    exact H ι b
  have hg := Budget.exchange (t:=t) (fun i j => sq_nonneg _)
    (fun i => b.orthonormal.inner_products_summable (A (b i))) he
  have ht (i j : ι) : t i j = ‖⟪b i,adjoint A (b j)⟫_ℂ‖^2 := by
    unfold t
    rw [← adjoint_inner_left,norm_inner_symm]
  simp_rw [ht,parseval] at hg
  exact hg

lemma Square.right (H : Square A M) (B : Operators E) :
    Square (A*B) (‖B‖^2*M) := by
  have he := (H.star.left (adjoint B)).star
  change Square (adjoint ((adjoint B).comp (adjoint A))) _ at he
  rw [adjoint_comp,adjoint_adjoint,adjoint_adjoint,adjoint.norm_map] at he
  exact he

end Polygon.Hexagon.Packet.Spectral.Window

