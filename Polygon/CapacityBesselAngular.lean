import Polygon.CapacityBesselSector

/-! Two angular integrations by parts on a Dirichlet sector.
The Wronskian vanishes at both endpoints. Only the interior
derivatives and continuous traces on the closed arc are used. -/

noncomputable section
namespace Polygon.Capacity.Arc
open Real Set MeasureTheory

lemma angular_moment {u v w : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 π))
    (hv : ContinuousOn v (Icc 0 π)) (hw : ContinuousOn w (Icc 0 π))
    (hd : ∀ t ∈ Ioo 0 π, HasDerivAt u (v t) t)
    (he : ∀ t ∈ Ioo 0 π, HasDerivAt v (w t) t)
    (hl : u 0 = 0) (hr : u π = 0) (n : ℕ) :
    moment w n = -((n+1:ℕ):ℝ)^2 * moment u n := by
  let k : ℝ := n+1
  let W := fun t => v t * sin (k*t) - u t * (k * cos (k*t))
  have hc : ContinuousOn W (Icc 0 π) := by
    unfold W
    exact (hv.mul (Continuous.continuousOn (by fun_prop))).sub
      (hu.mul (Continuous.continuousOn (by fun_prop)))
  have hW (t : ℝ) (ht : t ∈ Ioo 0 π) :
      HasDerivAt W (w t * basis n t + k^2 * (u t * basis n t)) t := by
    have hm := (hasDerivAt_id' t).const_mul k
    have h := ((he t ht).mul hm.sin).sub ((hd t ht).mul (hm.cos.const_mul k))
    convert! h using 1
    simp only [basis,Nat.cast_add,Nat.cast_one,k]
    ring
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 π)) :
      IntervalIntegrable (fun t => f t * basis n t) volume 0 π :=
    (hf.mul (continuous_basis n).continuousOn).intervalIntegrable_of_Icc pi_pos.le
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hc hW
    ((hi w hw).add ((hi u hu).const_mul (k^2)))
  rw [intervalIntegral.integral_add (hi w hw) ((hi u hu).const_mul (k^2)),
    intervalIntegral.integral_const_mul] at hh
  have hz : sin (k*π) = 0 := by
    rw [show k = ((n+1:ℕ):ℝ) by simp [k]]
    exact sin_nat_mul_pi _
  simp only [W,hz,hl,hr,mul_zero,sin_zero,zero_mul,sub_zero] at hh
  rw [moment,moment,neg_mul,Nat.cast_add,Nat.cast_one]
  exact eq_neg_of_add_eq_zero_left hh

end Polygon.Capacity.Arc
