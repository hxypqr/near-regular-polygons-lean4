import Polygon.OrbitWordParamConeGrazingSmooth

/-! # Uniform bounds in a full neighbourhood of grazing rays after the vertex time -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Grazing
open Slab

variable (W : Slab) {S : Set Rays}

lemma family (hS : IsCompact S) {G : Rays × ℝ → ℝ → ℂ} {f : Rays → ℝ → ℝ}
    (hG : ∀ z ∈ (S ×ˢ Icc (0:ℝ) b) ×ˢ Icc W.lo W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry G) z)
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ S, Measurable (f z) ∧ IntegrableOn (f z) (Ioc 0 b) ∧
      (∫ q in Ioc (0:ℝ) b, |f z q|) ≤ K) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ h p T : ℝ,
      IntegrableOn (fun t => (∫ q in Ioc (0:ℝ) b, f z q • G (z,q) t) *
        deriv (W.test h p T).φ t) (Ioc W.lo W.hi) ∧
      |p/h|^j * ‖W.against (fun t => ∫ q in Ioc (0:ℝ) b, f z q • G (z,q) t) h p T‖ ≤ C := by
  obtain ⟨C,hC,he⟩ := W.against_rapid (hS.prod isCompact_Icc) hG j
  refine ⟨K*C,by positivity,fun z hz h p T => ?_⟩
  have hc : ContinuousOn (Function.uncurry (fun v => G (z,v))) (Icc 0 b ×ˢ Icc W.lo W.hi) := by
    intro w hw
    exact ((hG ((z,w.1),w.2) ⟨⟨hz,hw.1⟩,hw.2⟩).continuousAt.comp
      (f:=fun y : ℝ × ℝ => ((z,y.1),y.2)) (by fun_prop)).continuousWithinAt
  obtain ⟨hm,hi,hb⟩ := hf z hz
  exact W.density_bound hm hi hc h p T hC hb j (fun q hq => he (z,q) ⟨hz,hq⟩ h p T)

theorem lag_rapid (χ : ContDiffBump (0:ℝ)) (hS : IsCompact S) (ha : 0 < a)
    (hs : ∀ z ∈ S, a ≤ z.1.1 ∧ z.1.1 ≤ π ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧
      z.2.1+z.2.2 < W.lo ∧ ∀ t ∈ Icc W.lo W.hi, χ.rOut < delayed z t) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ h p T : ℝ,
      |p/h|^j * ‖W.lag z.1.1 z.1.2 z.2.1 z.2.2 h p T‖ ≤ C := by
  obtain ⟨K,hK,hk⟩ := mass_bound ha
  have hI : ∀ z ∈ (S ×ˢ Icc (0:ℝ) χ.rOut) ×ˢ Icc W.lo W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry (innerPart χ)) z := by
    rintro ⟨⟨z,q⟩,t⟩ ⟨⟨hz,hq⟩,ht⟩
    obtain ⟨_,_,hr,hl,_,hd⟩ := hs z hz
    exact inner_smooth χ hr hl (lt_of_le_of_lt hq.2 (hd t ht))
  have hO : ∀ z ∈ (S ×ˢ Icc (0:ℝ) 1) ×ˢ Icc W.lo W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry (outer χ)) z := by
    rintro ⟨⟨z,q⟩,t⟩ ⟨⟨hz,hq⟩,ht⟩
    obtain ⟨hw,_,hr,hl,hd,_⟩ := hs z hz
    exact outer_smooth χ (ha.trans_le hw) hr hl (hd.trans_le ht.1) hq.1
  obtain ⟨C,hC,hc⟩ := family W (f:=fun z => mass z.1) hS hI hK (fun z hz =>
    ⟨mass_meas _,hk z.1 (hs z hz).1 (hs z hz).2.1 χ.rOut⟩) j
  have hw : (∫ q in Ioc (0:ℝ) 1, |Front.weight q|) ≤ π := by
    have he : ∀ q, |Front.weight q| = Front.weight q := fun q => abs_of_nonneg (by unfold Front.weight;positivity)
    simp_rw [he]
    exact Front.density.2.le
  obtain ⟨D,hD,hd⟩ := family W (f:=fun _ => Front.weight) hS hO pi_pos.le
    (fun _ _ => ⟨by unfold Front.weight;fun_prop,Front.density.1,hw⟩) j
  refine ⟨C+D,by positivity,fun z hz h p T => ?_⟩
  obtain ⟨hw₀,_,hr,hl,ht,hq⟩ := hs z hz
  obtain ⟨ii,bi⟩ := hc z hz h p T
  obtain ⟨io,bo⟩ := hd z hz h p T
  rw [W.lag_against (z:=z) (F:=Function.uncurry kernel) hr hl ht (fun _ _ => rfl)]
  have he : W.against (blend (fun v => smoothPulse (Function.uncurry kernel) (z,v))) h p T =
      W.against (fun t => ∫ q in Ioc (0:ℝ) χ.rOut, mass z.1 q • innerPart χ (z,q) t) h p T +
      W.against (fun t => ∫ v in Ioc (0:ℝ) 1, Front.weight v • outer χ (z,v) t) h p T := by
    unfold Slab.against
    simp only [intervalIntegral.integral_of_le W.ordered]
    rw [← neg_add,← integral_add ii io]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t hy
    dsimp only
    rw [complex_split χ (ha.trans_le hw₀) (hq t (Ioc_subset_Icc_self hy)),add_mul]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ |p/h|^j)).trans ?_
  rw [mul_add]
  exact add_le_add bi bo

end Grazing


end Polygon.Transfer.NormalForm.Cone
