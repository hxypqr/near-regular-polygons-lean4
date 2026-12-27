import Polygon.OrbitWordParamConeApexIdentity

/-! # Uniform estimates over the compactified parameter domain -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Apex

variable (W : Slab) (χ : ContDiffBump (0:ℝ))

theorem family {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set Z} (hS : IsCompact S) {G : Z → ℝ → ℂ}
    (hG : ∀ z ∈ S ×ˢ Icc W.lo W.hi, ContDiffAt ℝ ∞ (Function.uncurry G) z)
    {K : ℝ} (hK : 0 ≤ K) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : ℝ) (f : ℝ → ℝ), Measurable f → IntegrableOn f (Ioc 0 b) →
      (∫ q in Ioc (0:ℝ) b, |f q|) ≤ K → ∀ η : ℝ → Z, Continuous η → MapsTo η (Icc 0 b) S →
      ∀ h p T : ℝ, IntegrableOn (fun t => (∫ q in Ioc (0:ℝ) b, f q • G (η q) t) *
        deriv (W.test h p T).φ t) (Ioc W.lo W.hi) ∧
      |p/h|^j * ‖W.against (fun t => ∫ q in Ioc (0:ℝ) b, f q • G (η q) t) h p T‖ ≤ C := by
  obtain ⟨C,hC,he⟩ := W.against_rapid hS hG j
  refine ⟨K*C,by positivity,fun b f hm hi hb η hη hs h p T => ?_⟩
  have hc : ContinuousOn (Function.uncurry (fun v => G (η v))) (Icc 0 b ×ˢ Icc W.lo W.hi) := by
    intro w hw
    exact ((hG (η w.1,w.2) ⟨hs hw.1,hw.2⟩).continuousAt.comp
      (f:=fun y : ℝ × ℝ => (η y.1,y.2)) (by fun_prop)).continuousWithinAt
  exact W.density_bound hm hi hc h p T hC hb j (fun q hq => he (η q) (hs hq) h p T)

def box (a b : ℝ) : Set Shape :=
  (Icc a π ×ˢ Icc (-(2*π)) (2*π)) ×ˢ Icc 0 b ×ˢ Icc 0 1

lemma compact (ha : 0 < a) (b : ℝ) : IsCompact (enlarge '' box a b) := by
  have hc : IsCompact (box a b) := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  apply hc.image_of_continuousOn
  intro z hz
  have hk : 0 < κ z.1 := div_pos (ha.trans_le hz.1.1.1) pi_pos
  have hf : ContinuousAt (fun z : Shape => (κ z.1)⁻¹) z :=
    ContinuousAt.inv₀ (by unfold κ;fun_prop) hk.ne'
  exact (continuousAt_id.prodMk (ContinuousAt.rpow (by fun_prop) hf
    (Or.inr (inv_pos.mpr hk)))).continuousWithinAt


open Slab
theorem lag_rapid (ha : 0 < a) (hb : b < W.lo)
    (hs : ∀ R ∈ Icc 0 b, ∀ t ∈ Icc W.lo W.hi, χ.rOut < D R t) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Rays, shape z ∈ box a b → 0 < z.2.1 → 0 < z.2.2 → ∀ h p T : ℝ,
      |p/h|^j * ‖W.lag z.1.1 z.1.2 z.2.1 z.2.2 h p T‖ ≤ C := by
  obtain ⟨K,hK,hk⟩ := density_bound ha
  have hI : ∀ z ∈ (Icc 0 b ×ˢ Icc (0:ℝ) χ.rOut) ×ˢ Icc W.lo W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry (low χ)) z := by
    rintro ⟨⟨R,q⟩,t⟩ ⟨⟨hr,hq⟩,ht⟩
    exact low_smooth χ (lt_of_le_of_lt hq.2 (hs R hr t ht))
  have hO : ∀ z ∈ ((enlarge '' box a b) ×ˢ Icc (0:ℝ) 1) ×ˢ Icc W.lo W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry (high χ)) z := by
    rintro ⟨⟨u,q⟩,t⟩ ⟨⟨⟨z,hz,rfl⟩,hq⟩,ht⟩
    exact high_smooth χ (ha.trans_le hz.1.1.1) hz.2.2.1 hq.1
      (χ.rOut_pos.trans (hs z.2.1 hz.2.1 t ht))
  obtain ⟨C,hC,hc⟩ := family W (isCompact_Icc.prod isCompact_Icc) hI hK j
  have hw : (∫ q in Ioc (0:ℝ) 1, |Front.weight q|) ≤ π := by
    have he : ∀ q, |Front.weight q| = Front.weight q := fun q => abs_of_nonneg (by unfold Front.weight;positivity)
    simp_rw [he]
    exact Front.density.2.le
  obtain ⟨B,hB,hd⟩ := family W ((compact ha b).prod isCompact_Icc) hO pi_pos.le j
  refine ⟨C+B,by positivity,fun z hz hr hl h p T => ?_⟩
  have hw₀ : 0 < z.1.1 := ha.trans_le hz.1.1.1
  have ht : z.2.1+z.2.2 < W.lo := lt_of_le_of_lt hz.2.1.2 hb
  have hq := hs (z.2.1+z.2.2) hz.2.1
  let τ := z.2.1*z.2.2
  have hτ : 0 < τ := mul_pos hr hl
  obtain ⟨hi,hk'⟩ := hk z.1 hz.1.1.1 hz.1.1.2 τ hτ hz.2.2.2 (χ.rOut/τ)
  have hη : MapsTo (fun q => (z.2.1+z.2.2,τ*q)) (Icc 0 (χ.rOut/τ))
      (Icc 0 b ×ˢ Icc (0:ℝ) χ.rOut) := by
    intro q h
    exact ⟨hz.2.1,mul_nonneg hτ.le h.1, by
      change τ*q ≤ χ.rOut
      rw [mul_comm]
      exact (le_div_iff₀ hτ).mp h.2⟩
  obtain ⟨ii,bi⟩ := hc _ _ (density_meas z.1 τ) hi hk' _ (by fun_prop) hη h p T
  obtain ⟨io,bo⟩ := hd 1 Front.weight (by unfold Front.weight;fun_prop) Front.density.1 hw
    (fun q => (enlarge (shape z),q)) (by fun_prop) (fun _ h => ⟨⟨_,hz,rfl⟩,h⟩) h p T
  rw [W.lag_against (z:=z) (F:=Function.uncurry kernel) hr hl ht (fun _ _ => rfl)]
  have he : W.against (blend (fun v => smoothPulse (Function.uncurry kernel) (z,v))) h p T =
      W.against (fun t => ∫ q in Ioc (0:ℝ) (χ.rOut/τ), density z.1 τ q •
        low χ (z.2.1+z.2.2,τ*q) t) h p T +
      W.against (fun t => ∫ v in Ioc (0:ℝ) 1, Front.weight v •
        high χ (enlarge (shape z),v) t) h p T := by
    unfold Slab.against
    simp only [intervalIntegral.integral_of_le W.ordered]
    rw [← neg_add,← integral_add ii io]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t hy
    dsimp only
    rw [complex_split χ hw₀ hr hl (hq t (Ioc_subset_Icc_self hy)),add_mul]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ |p/h|^j)).trans ?_
  rw [mul_add]
  exact add_le_add bi bo

end Apex


end Polygon.Transfer.NormalForm.Cone
