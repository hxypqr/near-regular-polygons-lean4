import Polygon.OrbitWordParamConeGainSymbol

/-! # Uniform all-orders frequency expansion across compact strictly diffracting charts -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

def rayBand (W : Slab) (C : Cutoff) (z : Rays) (h t : ℝ) :=
  ∫ p, (C.chi 3 p:ℂ) * W.lagged z h p t

theorem StrictBand.transformed (H : StrictBand T d U) (hw : T-d < W.lo)
    (hc : Away C) (k : ℕ) :
    ∃ (A : ℕ → Rays → ℂ) (B : ℝ), 0 ≤ B ∧ A 0 = W.initial ∧
      (∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U, ‖A i z‖ ≤ M) ∧
      ∀ z ∈ U, ∀ h : ℝ, 0 < h → ∀ t : ℝ,
      Integrable (fun p => (C.chi 3 p:ℂ) * W.lagged z h p t) ∧
      ‖W.rayBand C z h t - profileSum C (fun i => A i z) k h ((z.2.1+z.2.2-t)/h)‖ ≤
        B*h^(k+1) := by
  obtain ⟨A,M,hM,hA,hb,he⟩ := H.polynomial hw k
  obtain ⟨a,ha,hc'⟩ := hc
  have hc : Away C := ⟨a,ha,hc'⟩
  have h₀ : Integrable (fun p => |C.chi 3 p|) :=
    ((smooth_chi hc).continuous.integrable_of_hasCompactSupport C.band.compact.mul_right).abs
  have hp : 0 ≤ ∫ p, |C.chi 3 p| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨A,(∫ p, |C.chi 3 p|) * (M/a^(k+1)),by positivity,hA,hb,fun z hz h hh t => ?_⟩

  let G := fun p => phase (p/h*(z.2.1+z.2.2-t)) * symbol (fun i => A i z) k (p/h)
  let F := fun p => (C.chi 3 p:ℂ) * W.lagged z h p t
  let G' := fun p => (C.chi 3 p:ℂ) * G p
  obtain ⟨hi,hg⟩ := transformed_symbol hc (fun i => A i z) k h (z.2.1+z.2.2-t)
  change Integrable G' at hi
  have hf : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp (smooth_chi hc).continuous.measurable).mul
      (W.lagged_meas (H.valid z hz).1.positive h t)
  have he' (p : ℝ) : ‖F p - G' p‖ ≤ |C.chi 3 p| * (M/a^(k+1)*h^(k+1)) :=
    symbol_err ha hc' (F:=fun p => W.lagged z h p t) (G:=G) (fun p => he z hz h p t) hh p
  have hf' : Integrable F := by
    have hi' : Integrable (F-G') := (h₀.mul_const _).mono'
      (hf.aestronglyMeasurable.sub hi.aestronglyMeasurable) (Eventually.of_forall he')
    simpa only [sub_add_cancel] using hi'.add hi
  refine ⟨hf',?_⟩
  unfold rayBand
  rw [← hg,← integral_sub hf' hi,mul_assoc,← integral_mul_const]
  exact norm_integral_le_of_norm_le (h₀.mul_const _) (Eventually.of_forall he')

end Polygon.Transfer.NormalForm.Cone.Slab
