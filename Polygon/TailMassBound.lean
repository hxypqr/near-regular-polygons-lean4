import Polygon.TailMass

/-! A concrete two-sided Hilbert-Schmidt estimate for the mass pencil. -/
noncomputable section
namespace Polygon.Tail
open Real Filter Topology
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {e : ℕ → E}

def weighted (R : Body) (e : ℕ → E) (B : E →L[ℂ] E) (p : ℕ × ℕ) :=
  (invRoot R p.1:ℂ) * ⟪e p.1,B (e p.2)⟫_ℂ * (invRoot R p.2:ℂ)

lemma weight_amgm (R : Body) (e : ℕ → E) (B : E →L[ℂ] E) (p : ℕ × ℕ) :
    ‖weighted R e B p‖ ^ 2 ≤ (loadColumn R e (ContinuousLinearMap.adjoint B) p +
      loadColumn R e B p.swap) * (1/2) := by
  rcases p with ⟨i,j⟩
  simp only [weighted,loadColumn,Prod.swap_prod_mk,ContinuousLinearMap.adjoint_inner_right,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [norm_inner_symm (B (e j)) (e i)]
  have h := mul_nonneg (sq_nonneg (invRoot R i ^ 2 - invRoot R j ^ 2))
    (sq_nonneg ‖⟪e i,B (e j)⟫_ℂ‖)
  linarith only [h]

theorem mass_bound (R : Body) (he : Orthonormal ℂ e) (B : E →L[ℂ] E) :
    Summable (fun p => ‖weighted R e B p‖ ^ 2) ∧
    ∑' p, ‖weighted R e B p‖ ^ 2 ≤ (∑' i, invRoot R i ^ 4) * ‖B‖ ^ 2 := by
  obtain ⟨hu,hu'⟩ := load_summable R he (ContinuousLinearMap.adjoint B)
  obtain ⟨hv,hv'⟩ := load_summable R he B
  have hh := (hu.add hv.prod_symm).mul_right (1/2)
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (weight_amgm R e B) hh
  refine ⟨hs,(hs.tsum_le_tsum (weight_amgm R e B) hh).trans ?_⟩
  rw [tsum_mul_right,hu.tsum_add hv.prod_symm]
  have hswap : (∑' p : ℕ × ℕ, loadColumn R e B p.swap) = ∑' p, loadColumn R e B p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (loadColumn R e B)
  rw [hswap]
  rw [ContinuousLinearMap.adjoint.norm_map] at hu'
  linarith

end Polygon.Tail
