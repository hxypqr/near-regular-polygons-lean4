import Polygon.OrbitHexWaveSommerfeldMoments

/-! Identification of arbitrary scalar profiles up to time-null sets. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

variable {f g : ℝ → ℝ}

lemma testing_zero (hi : IntegrableOn (fun t => testing (1/4) t * f t) (Ioi (0:ℝ)))
    (h : ∀ a : ℝ, 0 < a → (∫ t in Ioi (0:ℝ), testing a t * f t) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), f t = 0 := by
  have hm (k : ℕ) : (∫ t in Ioi (0:ℝ), node t ^ k * (testing (1/4) t * f t)) = 0 := by
    let a := 1/(4*((k:ℝ)+1))
    have ha : 0 < a := by unfold a;positivity
    have he (t : ℝ) : node t ^ k * (testing (1/4) t * f t) =
        (4*a*√(π*a) / (4*(1/4)*√(π*(1/4)))) * (testing a t * f t) := by
      have hw : (k:ℝ)*(-t^2) + -(t^2/(4*(1/4))) = -(t^2/(4*a)) := by
        unfold a
        field_simp
        ring
      rw [node,← exp_nat_mul,testing,testing,← hw,exp_add]
      field_simp
    simp_rw [he]
    rw [integral_const_mul,h a ha,mul_zero]
  filter_upwards [moments_zero hi hm,ae_restrict_mem measurableSet_Ioi] with t ht (hp : 0 < t)
  exact (mul_eq_zero.mp ht).resolve_left (show testing (1/4) t ≠ 0 by unfold testing;positivity)

theorem testing_unique
    (hf : ∀ a : ℝ, 0 < a → IntegrableOn (fun t => testing a t * f t) (Ioi (0:ℝ)))
    (hg : ∀ a : ℝ, 0 < a → IntegrableOn (fun t => testing a t * g t) (Ioi (0:ℝ)))
    (h : ∀ a : ℝ, 0 < a → (∫ t in Ioi (0:ℝ), testing a t * f t) =
                            ∫ t in Ioi (0:ℝ), testing a t * g t) :
    f =ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
  have hi (a : ℝ) (ha : 0 < a) :
      IntegrableOn (fun t => testing a t * (f t - g t)) (Ioi (0:ℝ)) := by
    simp_rw [mul_sub]
    exact (hf a ha).sub (hg a ha)
  have he (a : ℝ) (ha : 0 < a) :
      (∫ t in Ioi (0:ℝ), testing a t * (f t - g t)) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (hf a ha) (hg a ha),h a ha,sub_self]
  filter_upwards [testing_zero (f:=fun t => f t - g t) (hi _ (by norm_num)) he]
    with t ht using sub_eq_zero.mp ht

end Polygon.CornerRate.Angle.Sommerfeld
