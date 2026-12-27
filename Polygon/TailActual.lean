import Polygon.TailProfile

/-! All two-line data are constructed from the single mass embedding
and its singular vectors. No profile choices occur in the application. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : Body} {J : F →L[ℂ] E} {e : ℕ → E} {b : HilbertBasis ℕ ℂ F} {H : ℝ}

lemma profile_unit (he : Orthonormal ℂ e) (hι : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (hH : Level R H) : IsUnit (delta he hι H (1,1)) := by
  refine field_unit _ (factor R * (1+H)) ?_
  rintro ⟨q,s⟩
  let z := point H (velocity q) s
  have hp := factor_pos R
  have hh := hH.nonneg
  apply diag_unit b (c := fun i => mode R i z) (by positivity)
  · intro i
    have hx : eigen R i ≠ H := by
      intro hx
      have hh' := level_separated hH i
      rw [hx,sub_self,abs_zero] at hh'
      exact (gapRadius_pos R).not_ge hh'
    unfold mode
    apply div_ne_zero
    · have he : (eigen R i:ℂ) - z = shift (velocity q) (eigen R i-H) s := by
        unfold z point shift
        rw [Complex.ofReal_sub]
        ring
      rw [he]
      exact shift_ne (velocity_on q) (sub_ne_zero.mpr hx) s
    · exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg
        (eigen_gt R i) (norm_nonneg z)).ne'
  · intro i
    rw [mode_norm]
    exact diagonal_bound hh i (level_separated hH i) (point_ray H s (velocity_on q))
  · intro i
    exact unperturbed_mode he hι (normalizer_eq R b z) i

def actual_lines (he : Orthonormal ℂ e) (hι : ∀ i, J (b i) = (invRoot R i:ℂ) • e i)
    (hH : Level R H) : Lines R b J H := by
  letI : Nontrivial (OpField F) :=
    ⟨1,0,fun h => b.orthonormal.ne_zero 0
      (congrArg (fun T : OpField F => T (true,0) (b 0)) h)⟩
  exact {
    A := OpField F
    φ := value
    sup := fun _ _ h => BoundedContinuousFunction.norm_le_of_nonempty.mpr fun p => h p.1 p.2
    ev := fun q s Y => Y.norm_coe_le_norm (q,s)
    cont := fun q Y => Y.continuous.comp (continuous_const.prodMk continuous_id)
    S := fun q s => normalizer R b (point H (velocity q) s)
    scale := fun _ _ i => normalizer_eq _ _ _ i
    scales := fun q => (normalizer_cont R b).comp (show Continuous
      (fun s => point H (velocity q) s) by unfold point;fun_prop)
    δ := delta he hι H
    unit := profile_unit he hι hH
    eqn := fun _ _ _ => rfl }

open OrbitMark
variable {n : ℕ} [NeZero n] {hn : 3 ≤ n} {hR : Regular n R}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {ι : space n →L[ℝ] W}

/-- Analytic forms at the reference and the real weak eigenbasis
after pullback. No spectral line or complex inverse is assumed. -/
def AnalyticForms (hn : 3 ≤ n) (hR : Regular n R) (ι : space n →L[ℝ] W) : Prop :=
  ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : CompleteSpace F) (e : ℕ → E) (b : HilbertBasis ℕ ℂ F) (J : F →L[ℂ] E)
    (f : W → Coeff (Operators F) E), Orthonormal ℂ e ∧
    (∀ i, J (b i) = (invRoot R i:ℂ) • e i) ∧ f 0 = (1,1) ∧ AnalyticAt ℂ f 0 ∧
    WeakModes hn hR ι b (gramCLM J) f

theorem AnalyticForms.coefficients (h : AnalyticForms hn hR ι) : Coefficients hn hR ι := by
  obtain ⟨E,F,aE,iE,cE,aF,iF,cF,e,b,J,f,he,hJ,h₀,hf,hw⟩ := h
  exact ⟨E,F,aE,iE,cE,aF,iF,cF,e,b,J,f,he,hJ,h₀,hf,hw,fun _ hH => ⟨actual_lines he hJ hH⟩⟩

theorem AnalyticForms.contours (h : AnalyticForms hn hR ι) : Contours hn hR ι :=
  h.coefficients.pullback.forms.pencils.resolvents.contours

theorem AnalyticForms.estimates (h : AnalyticForms hn hR ι) : Estimates hn hR :=
  h.contours.disks.estimates

end Polygon.Tail
