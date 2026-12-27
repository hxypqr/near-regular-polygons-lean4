import Polygon.OrbitSectorLaplace

/-! Uniqueness of even continuous wave responses from the positive
Gaussian time averages, by the change of variables u=t². -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Weierstrass
open Real Filter Topology MeasureTheory Set

theorem gaussian_unique (f : ℝ → ℝ) (hc : Continuous f)
    (he : ∀ x, f |x| = f x)
    (hi : Integrable (fun t => exp (-t^2) * f t))
    (hm : ∀ k : ℕ, (∫ t, exp (-((k:ℝ)+1)*t^2) * f t) = 0) :
    ∀ t, f t = 0 := by
  let g := fun u : ℝ => exp (-u) * f (√u) / (2*√u)
  have heq (x : ℝ) (hx : 0 < x) :
      (2*x) * g (x^2) = exp (-x^2) * f x := by
    unfold g
    rw [sqrt_sq hx.le,mul_div_cancel₀ _ (by positivity)]
  have hg : IntegrableOn g (Ioi (0:ℝ)) := by
    apply (integrableOn_Ioi_comp_rpow_iff g (show (2:ℝ) ≠ 0 by norm_num)).mp
    refine hi.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    simp only [abs_of_pos (show (0:ℝ) < 2 by norm_num),show (2:ℝ)-1 = 1 by norm_num,
      rpow_one,rpow_two,smul_eq_mul,heq _ ht]
  have hp (k : ℕ) : (∫ x in Ioi (0:ℝ), exp (-x)^k * g x) = 0 := by
    rw [← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num)]
    let φ := fun t : ℝ => exp (-((k:ℝ)+1)*t^2) * f t
    have hz : (∫ t in Ioi (0:ℝ), φ t) = 0 := by
      have h : (∫ t, φ |t|) = 0 := by simpa only [φ,sq_abs,he] using hm k
      rw [integral_comp_abs] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) hz
    intro t ht
    change 0 < t at ht
    simp only [show (2:ℝ)-1 = 1 by norm_num,rpow_one,rpow_two,smul_eq_mul,φ]
    rw [mul_left_comm,heq _ ht,← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
    ring_nf
  have hu (t : ℝ) (ht : t ≠ 0) : f t = 0 := by
    have h₀ := sq_pos_of_ne_zero ht
    have h₁ : ContinuousAt g (t^2) := by
      unfold g
      exact ((continuous_exp.comp continuous_neg).continuousAt.mul
        (hc.comp continuous_sqrt).continuousAt).div
        (continuousAt_const.mul continuous_sqrt.continuousAt) (by positivity)
    have h₂ := CornerRate.Sector.moment_unique hg h₁ h₀ hp
    have h₃ := heq |t| (abs_pos.mpr ht)
    rw [sq_abs,h₂,mul_zero,he] at h₃
    exact (mul_eq_zero.mp h₃.symm).resolve_left (exp_pos _).ne'
  intro t
  by_cases ht : t = 0
  · subst t
    exact tendsto_nhds_unique (hc.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx using (hu x (ne_of_gt hx)).symm))
  exact hu t ht

end Polygon.Hexagon.Packet.Spectral.Weierstrass
