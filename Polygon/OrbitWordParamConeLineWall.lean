import Polygon.OrbitWordParamConeLineTangent

/-! # Uniform slice decay on closed domains invariant along a moving tangent -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
variable {z : Foci} {v : Plane}

def Invariant (U : Set Plane) (e : Plane) :=
  ∀ y : Plane, ∀ s : ℝ, y+s • e ∈ U ↔ y ∈ U

theorem wall_pass (hg : Good v z) :
    ∃ d : ℝ, 0 < d ∧ ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
      Function.support f ⊆ Metric.closedBall z.1 (d/2) →
      ∀ (T : ℝ) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
        ∀ w ∈ Metric.closedBall z d, ∀ e ∈ Metric.closedBall v d, ‖e‖ ≤ 1 →
        ∀ U : Set Plane, IsClosed U → Invariant U e →
        ‖∫ y in U, integrand W V f T h w y‖ ≤ C*h^k := by
  obtain ⟨d,hd,hh⟩ := hg.moving
  refine ⟨d,hd,fun W V f hf hsf T k => ?_⟩
  obtain ⟨C,hC,hc⟩ := moving_bound hh W V hf T k
  let B := Metric.closedBall z.1 d
  have hB : IsCompact B := isCompact_closedBall ..
  have hp := mass_pos
  refine ⟨C*volume.real B/cutMass,by positivity,fun h hu w hw e he hv U hU ht => ?_⟩
  let F := U.indicator (integrand W V f T h w)
  have hmem (y t) : translated y (d • e) t ∈ U ↔ y ∈ U := by
    rw [translated,smul_smul]
    exact ht _ _
  have hm (y) (hy : y ∈ U) (t : ℝ) : F (translated y (d • e) t) =
      integrand W V f T h w (translated y (d • e) t) :=
    indicator_of_mem ((hmem y t).mpr hy) _
  have hcont : ContinuousOn (fun a : Plane × ℝ => F (translated a.1 (d • e) a.2))
      ((B ∩ U) ×ˢ Icc 0 1) :=
    ((shifted_cont (v:=d • e) (fun _ hz => hh _ hz _ he) hw W V hf T h).mono
      (prod_mono inter_subset_left (Subset.refl _))).congr (fun _ hz => hm _ hz.1.2 _)

  have hs : ∀ t ∈ Ioc (0:ℝ) 1, ∀ y ∉ B ∩ U, F (translated y (d • e) t) = 0 := by
    intro t ht y hy
    by_cases hy' : y ∈ U
    · rw [hm y hy']
      have he : f (translated y (d • e) t) = 0 := by
        by_contra hn
        have ha := hsf (show translated y (d • e) t ∈ Function.support f from hn)
        refine hy ⟨?_,hy'⟩
        refine (dist_triangle _ (translated y (d • e) t) _).trans ?_
        exact (add_le_add (chart_shift hd hv y (Ioc_subset_Icc_self ht))
          (Metric.mem_closedBall.mp ha)).trans_eq (add_halves d)
      simp only [integrand,he,zero_mul]
    exact indicator_of_notMem (mt (hmem y t).mp hy') _
  have ha (y : Plane) (hy : y ∈ B ∩ U) :
      ‖∫ t in (0:ℝ)..1, (cut t:ℂ) * F (translated y (d • e) t)‖ ≤ C*h^k := by
    simp_rw [hm y hy.2]
    have he := hc h hu (y,w.2) (spatial_movement hw hy.1) e he
    simpa only [lineTest,p₁,p₂,integrand,localWeight,mul_assoc] using he
  rw [←integral_indicator hU.measurableSet]
  have hvol : volume.real (B ∩ U) ≤ volume.real B :=
    measureReal_mono inter_subset_left hB.measure_lt_top.ne
  refine (translated_bound (hB.inter_right hU) hcont hs ha).trans ?_
  have h₁ : 0 ≤ C*h^k := mul_nonneg hC (pow_nonneg hu.1.le _)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol h₁) hp.le).trans_eq
    (by ring)

lemma parallel {u v : Plane} (hv : inner ℝ u v = 0) (a : ℝ) :
    Invariant {y | inner ℝ u y ≤ a} v := by
  intro y s
  simp [inner_add_right,real_inner_smul_right,hv]

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
