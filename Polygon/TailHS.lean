import Polygon.TailMassBound

/-! Bounded linear realization of the weighted mass matrix in ℓ². -/
noncomputable section
namespace Polygon.Tail
open Real Filter Topology
open scoped InnerProductSpace ENNReal

abbrev HS := ↥(lp (fun _ : ℕ × ℕ => ℂ) 2)

lemma hs_hasSum (X : HS) : HasSum (fun p => ‖X p‖ ^ 2) (‖X‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) X)

lemma hs_mem {f : ℕ × ℕ → ℂ} (hf : Summable (fun p => ‖f p‖ ^ 2)) : Memℓp f 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hf

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {e : ℕ → E}

def massMap (R : Body) (he : Orthonormal ℂ e) : (E →L[ℂ] E) →ₗ[ℂ] HS where
  toFun B := ⟨weighted R e B,hs_mem (mass_bound R he B).1⟩
  map_add' B C := by
    apply lp.ext
    funext p
    change weighted R e (B+C) p = weighted R e B p + weighted R e C p
    simp [weighted,mul_add,add_mul]
  map_smul' c B := by
    apply lp.ext
    funext p
    change weighted R e (c • B) p = c * weighted R e B p
    simp only [weighted,smul_apply,inner_smul_right]
    ring

def massCLM (R : Body) (he : Orthonormal ℂ e) : (E →L[ℂ] E) →L[ℂ] HS :=
  (massMap R he).mkContinuous (√(∑' i, invRoot R i ^ 4)) (by
    intro B
    have h := (hs_hasSum (massMap R he B)).tsum_eq
    have hp : 0 ≤ ∑' i, invRoot R i ^ 4 := tsum_nonneg fun _ => by positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp,← h]
    exact (mass_bound R he B).2)

lemma massCLM_apply (R : Body) (he : Orthonormal ℂ e) (B : E →L[ℂ] E) (p : ℕ × ℕ) :
    massCLM R he B p = weighted R e B p := rfl

end Polygon.Tail
