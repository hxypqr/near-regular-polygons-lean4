import Polygon.HeatCutLimits
import Polygon.FromCapacity

/-! # Uniform estimates for the possible limiting cut profiles

The entire class is the image of the normalized hinge measures.
The bound at a fixed positive time follows from the continuous profile
on the compact half-side. The four-time threshold works simultaneously
for all these measures, including measures supported at a vertex. -/

noncomputable section
namespace Polygon.HeatSample
open Clusters Filter Topology MeasureTheory Real
variable {R : Body} {g : ℕ → Boundary R → ℝ} {s : Boundary R → ℝ}
    {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ} {n : ℕ}
    {E Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {X : Ω → ℝ}

def Responses (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ) (q : ℝ → ℝ)
    (F : ℝ → ℝ) : Prop :=
  ∃ μ : Measure (Boundary R), IsProbabilityMeasure μ ∧ HingeCut s q μ ∧
    ∀ t : ℝ, 0 < t → F t = ∫ x, boundaryProfile (eigen R) g t x ∂μ

theorem response_bound (hp : SideProfile (eigen R) g s J) (q : ℝ → ℝ) :
    ∃ L : ℝ → ℝ, (∀ t, 0 ≤ L t) ∧
      ∀ F, Responses g s q F → ∀ t, 0 < t → |F t| ≤ L t := by
  have h (t : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      (0 < t → ∀ x, ‖boundaryProfile (eigen R) g t x‖ ≤ C) := by
    by_cases ht : 0 < t
    · obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hp.2 t ht).1
      exact ⟨max C 0,le_max_right _ _,fun _ x => by
        rw [(hp.2 t ht).2]
        exact (hC _ (hp.1 x)).trans (le_max_left _ _)⟩
    exact ⟨0,le_rfl,fun h' => (ht h').elim⟩
  choose L hL hu using h
  refine ⟨L,hL,?_⟩
  rintro F ⟨μ,hμ,_,hF⟩ t ht
  rw [hF t ht,← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const
    (μ:=μ) (f:=boundaryProfile (eigen R) g t) (Eventually.of_forall (hu t ht))

theorem response_bracket (hp : SideProfile (eigen R) g s J) (hb : Hinge.Bridge ρ X q J) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ F, Responses g s q F →
      Four.bracket e (fun x => F (x^2*T)) ≤ -Real.exp (-0.28/T) := by
  obtain ⟨e,h₀,he,h⟩ := (Hinge.four_time (Θ:=ℝ) hb).exists
  refine ⟨e,h₀,he,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with T hT (ht : 0 < T)
  rintro F ⟨μ,hμ,hm,hF⟩
  obtain ⟨ν,Y,hν,hy,hi,hj⟩ := (hm.normalize hb.1).asMixture hb.1 hp
  have hx (t : ℝ) (ha : 0 < t) : F t = ∫ a, Y a t ∂ν := (hF t ha).trans (hj t ha)
  simp only [Four.bracket]
  rw [hx _ (by positivity),hx _ (by positivity),hx _ (by positivity),hx _ (by positivity)]
  exact hT ν Y hy hi

theorem limits_of_boundary (D : Atlas n R E)
    (h : BoundaryLimits D g (HingeCut s q)) (hg : Growth (eigen R) g) :
    CutLimits R D.Q (Responses g s q) := by
  have S := variationalFacts Trials.exists_admissible strict_unconditional
  intro K hK
  by_cases hz : ∃ᶠ i in atTop, loss D.Q (K i) = 0
  · obtain ⟨φ,hφ,hzero⟩ := extraction_of_frequently_atTop hz
    refine ⟨φ,fun _ _ => 0,fun _ => 0,hφ,?_,fun _ _ => tendsto_const_nhds,Or.inl hzero⟩
    intro H t _
    simp only [hzero,div_zero]
    exact tendsto_const_nhds
  have hpos : ∀ᶠ i in atTop, 0 < loss D.Q (K i) :=
    (not_frequently.mp hz).mono fun i h' => lt_of_le_of_ne
      (sub_nonneg.mpr (S.domain (D.encloses (K i)) 0)) (Ne.symm h')
  obtain ⟨σ,hσ,hσ'⟩ := extraction_of_frequently_atTop hpos.frequently
  obtain ⟨φ,μ,hφ,hμ,ha,hg'⟩ := h (K ∘ σ) (hK.subseq hσ) hσ'
  let τ := σ ∘ φ
  have hτ : StrictMono τ := hσ.comp hφ
  let w := levelWeight (eigen R) g μ
  have hw : ShiftLimit (fun i => eigen (D.Q (K (τ i)))) (fun i => eigen (K (τ i)))
      (fun i => loss D.Q (K (τ i))) (eigen R) w := by
    intro Λ I hI
    unfold w
    rw [hg.levelWeight_eq μ Λ I hI]
    exact hg' Λ I hI
  have hs (t : ℝ) (ht : 0 < t) := hg.response_hasSum (eigen_nonneg R) μ ht
    (heat_summable R (half_pos ht))
  let c := fun H t => ∑ Λ ∈ levels (eigen R) (gapCutoff R H), response w t Λ
  refine ⟨τ,c,fun t => ∑' Λ, response w t Λ,hτ,?_,
    fun t ht => response_limit (gapCutoff_cofinal R) (hs t ht).summable,
    Or.inr ⟨μ,hμ,ha,fun t ht => (hs t ht).tsum_eq⟩⟩
  intro H t _
  have h₀ := hK.subseq hτ
  have hcut := cut_limit (x := fun i => eigen (D.Q (K (τ i))))
    (y := fun i => eigen (K (τ i))) (B := fun i => loss D.Q (K (τ i)))
    (fun i => hσ' (φ i)) (fun i => S.domain (D.encloses _))
    (Selection.spectral_continuity scaled_inclusion (D.close h₀))
    (Selection.spectral_continuity scaled_inclusion h₀) hw (gapCutoff_iff R H) t
  simpa only [cut_body] using hcut

theorem uniform_of_boundary (D : Atlas n R E)
    (h : BoundaryLimits D g (HingeCut s q)) (hg : Growth (eigen R) g)
    (hp : SideProfile (eigen R) g s J) (hb : Hinge.Bridge ρ X q J) :
    UniformCuts R D.Q := by
  obtain ⟨L,hl,hL⟩ := response_bound hp q
  obtain ⟨e,he⟩ := response_bracket hp hb
  exact ⟨Responses g s q,L,e,limits_of_boundary D h hg,hl,hL,he⟩

end Polygon.HeatSample

