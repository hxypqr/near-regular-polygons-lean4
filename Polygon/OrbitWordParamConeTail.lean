import Polygon.OrbitHexWaveConeFourier

/-! # Fourier tails uniform in compact families of cone radii -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {d : ℝ} {S : Set Z}

lemma partial_smooth {f : Z → ℝ → ℂ} {z : Z × ℝ} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) z) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun p => deriv (f p))) z := by
  have ha : ContDiffAt ℝ ∞ (Function.uncurry (fun p : Z × ℝ => f p.1)) (z,z.2) :=
    hf.comp (g:=Function.uncurry f) (f:=fun w : (Z × ℝ) × ℝ => (w.1.1,w.2)) (z,z.2) (show ContDiffAt ℝ ∞ (fun w : (Z × ℝ) × ℝ => (w.1.1,w.2)) (z,z.2) by fun_prop)
  have hb : ContDiffAt ℝ ∞ (@Prod.snd Z ℝ) z := contDiff_snd.contDiffAt
  exact (ha.fderiv hb (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))

theorem uniform_tail (hd : 0 < d) (hs : IsCompact S) {A : Z → ℝ → ℂ}
    (ha : ∀ z ∈ S ×ˢ Set.Icc 0 d, ContDiffAt ℝ ∞ (Function.uncurry A) z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ S, ∀ q : ℝ, |q| * ‖tail (A z) d q‖ ≤ B := by
  have hc : ContinuousOn (Function.uncurry A) (S ×ˢ Set.Icc 0 d) :=
    fun z hz => (ha z hz).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (Function.uncurry (fun p => deriv (A p))) (S ×ˢ Set.Icc 0 d) :=
    fun z hz => (partial_smooth (ha z hz)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hc'
  refine ⟨max 0 (D+D+B*|d-0|),le_max_left ..,fun x hx q => ?_⟩
  have h₁ (t : ℝ) (ht : t ∈ Set.uIcc 0 d) : ContDiffAt ℝ ∞ (A x) t := by
    rw [Set.uIcc_of_le hd.le] at ht
    exact (ha (x,t) ⟨hx,ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ : ContinuousOn (deriv (A x)) (Set.uIcc 0 d) :=
    fun t ht => (((h₁ t ht).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y:=(1:ℝ)))).continuousWithinAt
  let w (t : ℝ) := phase (q*t)
  let z := (q:ℂ) * Complex.I
  have hp : Continuous w := by unfold w phase;fun_prop
  have hw (t : ℝ) : HasDerivAt w (z * w t) t := by
    have he := (((hasDerivAt_id' t).const_mul q).ofReal_comp.mul_const Complex.I).cexp
    convert he using 1 <;> first | rfl | (simp [w,z,phase]; ring)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => ((h₁ t ht).differentiableAt (by simp)).hasDerivAt)
    (fun t _ => hw t) h₂.intervalIntegrable ((continuous_const.mul hp).intervalIntegrable _ _)
  have he : (∫ t in (0:ℝ)..d, A x t * (z * w t)) = z * tail (A x) d q := by
    unfold tail
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _
  have hn (t : ℝ) : ‖w t‖ = 1 := norm_phase _
  have hz : ‖z‖ = |q| := by simp [z]
  rw [← hz,← norm_mul,← he,h]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans ?_) ?_).trans
    (le_max_right ..))
  · rw [norm_mul,norm_mul,hn,hn,mul_one,mul_one]
    exact add_le_add (hD (x,d) ⟨hx,hd.le,le_rfl⟩) (hD (x,0) ⟨hx,le_rfl,hd.le⟩)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [norm_mul,hn,mul_one]
  exact hB (x,t) ⟨hx,by simpa only [Set.uIcc_of_le hd.le] using Set.uIoc_subset_uIcc ht⟩

end Cone

end Polygon.Transfer.NormalForm
