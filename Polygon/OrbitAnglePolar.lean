import Polygon.OrbitAngleWeights

/-! # Squared radius and polar angle in wall-distance coordinates -/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set

def sector (δ : ℝ) : Set (ℝ × ℝ) := Ioo 0 (π-δ) ×ˢ Ioi 0

def distances (δ : ℝ) (p : ℝ × ℝ) :=
  (sqrt p.2 * sin p.1, sqrt p.2 * sin (δ+p.1))

def differential (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![sqrt p.2*cos p.1, sin p.1/(2*sqrt p.2);
       sqrt p.2*cos (δ+p.1), sin (δ+p.1)/(2*sqrt p.2)]).toContinuousLinearMap

variable {δ : ℝ} {p : ℝ × ℝ}

lemma distance_deriv (hp : 0 < p.2) :
    HasFDerivAt (distances δ) (differential δ p) p := by
  have hr := ((hasDerivAt_id' p.2).sqrt hp.ne').comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜:=ℝ))
  have h₁ := (hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜:=ℝ))
  have h₂ := ((hasDerivAt_id' p.1).const_add δ).sin.comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜:=ℝ))
  unfold differential
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (hr.mul h₁) (hr.mul h₂) using 1
  apply ContinuousLinearMap.ext
  intro q
  ext <;> simp [smul_smul] <;> ring_nf <;> simp

lemma distance_det (hp : 0 < p.2) :
    (differential δ p).det = sin δ / 2 := by
  have hs := sqrt_pos_of_pos hp
  simp only [differential,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  field_simp
  rw [sin_add,cos_add]
  linear_combination sin δ * (sin_sq_add_cos_sq p.1)

private lemma first_angle (h : p ∈ sector δ) (hd : δ ∈ Ioo 0 π) :
    p.1 ∈ Ioo 0 π ∧ δ+p.1 ∈ Ioo 0 π := by
  have h₁ := h.1.1
  have h₂ := h.1.2
  exact ⟨⟨h₁,by linarith [hd.1]⟩,⟨by linarith [hd.1],by linarith⟩⟩

private def inverseAngle (δ : ℝ) (z : ℝ × ℝ) :=
  π/2 - arctan ((z.2-cos δ*z.1)/(sin δ*z.1))

private lemma left (hd : δ ∈ Ioo 0 π) (hp : p ∈ sector δ) :
    inverseAngle δ (distances δ p) = p.1 := by
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  obtain ⟨ha, _⟩ := first_angle hp hd
  have hq := sqrt_pos_of_pos hp.2
  have h := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have he : ((distances δ p).2 - cos δ * (distances δ p).1) /
      (sin δ * (distances δ p).1) = tan (π/2-p.1) := by
    simp only [distances,tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,sin_add]
    field_simp
    ring
  rw [inverseAngle,he,arctan_tan (by linarith [ha.2]) (by linarith [ha.1])]
  ring

lemma distance_bij (hd : δ ∈ Ioo 0 π) :
    BijOn (distances δ) (sector δ) (Ioi 0 ×ˢ Ioi 0) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := first_angle hp hd
    exact ⟨mul_pos (sqrt_pos_of_pos hp.2) (sin_pos_of_pos_of_lt_pi ha.1 ha.2),
      mul_pos (sqrt_pos_of_pos hp.2) (sin_pos_of_pos_of_lt_pi hb.1 hb.2)⟩
  · intro p hp q hq he
    have h : p.1 = q.1 := by rw [← left hd hp,← left hd hq,he]
    have ha := (first_angle hp hd).1
    have hs := sin_pos_of_pos_of_lt_pi ha.1 ha.2
    have ht := congrArg Prod.fst he
    simp only [distances,← h] at ht
    exact Prod.ext h ((sqrt_inj hp.2.le hq.2.le).mp (mul_right_cancel₀ hs.ne' ht))
  rintro ⟨x,y⟩ ⟨(hx : 0 < x),(hy : 0 < y)⟩
  let w := (y-cos δ*x)/(sin δ*x)
  let a := π/2-arctan w
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  have ha : 0 < a := sub_pos.mpr (arctan_lt_pi_div_two w)
  have hb : a < π-δ := by
    have he : tan (δ-π/2) < w := by
      rw [show δ-π/2 = -(π/2-δ) by ring,tan_neg,tan_eq_sin_div_cos,sin_pi_div_two_sub,
        cos_pi_div_two_sub]
      unfold w
      field_simp
      linarith
    have ht := arctan_strictMono he
    rw [arctan_tan (by linarith [hd.1]) (by linarith [hd.2])] at ht
    unfold a
    linarith
  have hsa := sin_pos_of_pos_of_lt_pi ha (by linarith [hd.1])
  refine ⟨(a,(x/sin a)^2),⟨⟨ha,hb⟩,show 0 < (x/sin a)^2 by positivity⟩,?_⟩
  have hw : cos a / sin a = w := by
    rw [show a = π/2-arctan w from rfl,cos_pi_div_two_sub,sin_pi_div_two_sub,
      ← tan_eq_sin_div_cos,tan_arctan]
  simp only [distances,sqrt_sq (div_pos hx hsa).le,div_mul_cancel₀ _ hsa.ne',Prod.mk.injEq,
    true_and,sin_add]
  unfold w at hw
  field_simp at hw ⊢
  linarith

lemma weight_distances (hd : δ ∈ Ioo 0 π) (hp : 0 < p.2) (t : ℝ) :
    weight δ t (distances δ p) = exp (-(eps t*p.2)) := by
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  have h : sin p.1^2 + sin (δ+p.1)^2 - 2*cos δ*sin p.1*sin (δ+p.1) = sin δ^2 := by
    rw [sin_add]
    linear_combination (sin δ)^2 * (sin_sq_add_cos_sq p.1) -
      (sin p.1)^2 * (sin_sq_add_cos_sq δ)
  simp only [weight,gaussian,distances,coeff,mul_pow,sq_sqrt hp.le]
  congr 1
  field_simp
  linear_combination -(eps t*p.2)*h + (2 * eps t * cos δ * sin p.1 * sin (δ+p.1)) *
    (sq_sqrt hp.le)

end CornerRate.Angle
end Polygon
