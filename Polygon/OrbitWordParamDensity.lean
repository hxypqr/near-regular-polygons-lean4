import Polygon.OrbitWordParamWindow

/-! # Removing the radial factors at the actual moving cut -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n : ℕ} [NeZero n] {l s T : Arms m} {p : ℝ}

def radial (l s : Arms m) := ∏ i, √(s i * (l i - s i))

def geometricLength (l : Arms m) := ∏ i, √(l i)

def angular (D : Circuit n (m+1)) : ℝ :=
  ∑ η : Fin (m+1) → Bool, (-1:ℝ)^(D.hits + ∑ i, (η i).toNat) *
    ∏ i, cone n (D.angle i (η i))

lemma angular_eq (D : Circuit n (m+1)) :
    angular D = D.W * geometricLength (lengths D 0) := by
  have hp : 0 < geometricLength (lengths D 0) :=
    prod_pos fun i _ => Real.sqrt_pos.mpr (D.length_pos i)
  rw [← D.sheet_sum,sum_mul]
  apply sum_congr rfl
  intro η _
  rw [Circuit.lift,prod_div_distrib,mul_assoc]
  exact congrArg (_ * ·) (div_mul_cancel₀ _ hp.ne').symm

lemma det_radial (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) :
    radial l s * |(fderiv ℝ (transform (scales l s p)) 0).det| =
      geometricLength l * (√p)^(m+1) := by
  rw [transform_det (scales_smooth hs hp),abs_of_pos (prod_pos (fun i _ => scales_positive hs hp i)),
    radial,geometricLength,← prod_mul_distrib,
    show (√p)^(m+1) = ∏ _ : Fin (m+1), √p by simp,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have h := (hs i).1
  have e := sub_pos.mpr (hs i).2
  have h' := h.trans (hs i).2
  rw [scales_zero hs,← Real.sqrt_mul (by positivity),← Real.sqrt_mul h'.le,transverse,
    mul_div_cancel₀ _ (by positivity),mul_comm p]

theorem Chart.transport_radial (C : Chart l T s p)
    (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) (a : V m → ℂ) :
    (geometricLength l * (√p)^(m+1)) • transport C.g C.U a 0 =
      radial l s • a 0 := by
  have h : 0 < |(fderiv ℝ (transform (scales l s p)) 0).det| := by
    rw [transform_det (scales_smooth hs hp),abs_pos]
    exact (prod_pos fun i _ => scales_positive hs hp i).ne'
  rw [C.inverse.transport_zero C.origin,← det_radial hs hp,smul_smul,mul_inv_cancel_right₀ h.ne']

theorem principal_radial {D : Circuit n (m+1)} (hs : D.Cuts s) (hp : 0 < p) :
    ((√p)^(m+1)) * (∑ η, D.principal s η p) = D.W := by
  rw [mul_sum,← D.sheet_sum]
  apply sum_congr rfl
  intro η _
  rw [Circuit.principal,D.normal_density hs hp]
  unfold Circuit.density
  simp_rw [fun i => radial_cancel (D.length_pos i) (hs i).1 (hs i).2 hp]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,mul_left_comm,
    mul_div_cancel₀ _ (by positivity)]
  rfl

theorem Chart.transport_error {D : Circuit n (m+1)} {u : Arms m} (hu : D.Cuts u)
    (C : Chart l T s p) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) (a : V m → ℂ) :
    (geometricLength l * (√p)^(m+1)) *
      ‖transport C.g C.U a 0 - (↑(∑ η, D.principal u η p):ℂ)‖ ≤
      ‖radial l s • a 0 - (↑(angular D):ℂ)‖ +
        |D.W| * ‖geometricLength l - geometricLength (lengths D 0)‖ := by
  have h : 0 ≤ geometricLength l * (√p)^(m+1) :=
    mul_nonneg (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
  have he : (√p)^(m+1) • (↑(∑ η, D.principal u η p):ℂ) = ↑D.W := by
    rw [Complex.real_smul,← Complex.ofReal_mul,principal_radial hu hp]
  rw [← Real.norm_of_nonneg h,← norm_smul,smul_sub,C.transport_radial hs hp,mul_smul,he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (↑(angular D):ℂ) _).trans (add_le_add le_rfl ?_)
  rw [angular_eq,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,mul_comm (geometricLength l),← mul_sub,norm_mul,Real.norm_eq_abs D.W,norm_sub_rev]

end Polygon.Transfer.NormalForm
