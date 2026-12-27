import Polygon.OrbitHexWaveSommerfeldFastSum

/-! The two-slice fusion error has an absolutely summable diagonal with
rapidly decreasing ℓ¹ norm, uniformly on every fixed spectral slope class. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Tail Transfer NormalForm.Cone

variable {C D E : Cutoff} {W V Z : Slab} {t s σ : ℝ}

lemma padded_scalar_bound {K : Body} {T : Operators (Mass K)} {d : ℕ → ℂ}
    (ha : ∀ i, T (basis K i) = d i • basis K i) (i : ℕ) : ‖d i‖ ≤ ‖padded K T‖ := by
  have hz := (padded K T).le_opNorm (basis K i).val
  rw [padded_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hz
  change ‖T (basis K i)‖ ≤ ‖padded K T‖ * ‖basis K i‖ at hz
  rwa [ha,norm_smul,(basis K).orthonormal.norm_eq_one,mul_one,mul_one] at hz

lemma double_diagonal (K : Body) (W V : Slab) (hd : Away D) (hc : Away C)
    (h t s : ℝ) (i : ℕ) :
    (smooth K W hd h t * smooth K V hc h s) (basis K i) =
      (smoothCoeff K W hd h t i * smoothCoeff K V hc h s i) • basis K i := by
  change smooth K W hd h t (smooth K V hc h s (basis K i)) = _
  rw [smooth_diagonal,map_smul,smooth_diagonal,smul_smul,mul_comm]

lemma double_absolute (W V : Slab) (hd : Away D) (hc : Away C) (hσ : 0 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K →
      ∀ (h t s : ℝ), 0 < h → h ≤ 1 →
      Budget (M/h^2) (fun i => ‖smoothCoeff K W hd h t i * smoothCoeff K V hc h s i‖) := by
  obtain ⟨M,hM,hm⟩ := smooth_absolute V hc hσ
  have hp := cap_nonneg W hd
  refine ⟨cap W hd * M,by positivity,fun K hs h t s hh hu => ?_⟩
  rw [mul_div_assoc]
  refine ((hm K hs h s hh hu).mul hp).mono (fun i => norm_nonneg _) (fun i => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (scalar_cap W hd K h t i) (norm_nonneg _)

theorem Merge.absolute (H : Merge D C E) (hd : Away D) (hc : Away C) (he : Away E)
    (hw : W.Captures t) (hv : V.Captures s) (hz : Z.Captures (t+s)) (hσ : 0 < σ)
    (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K → ∀ h : ℝ, 0 < h → h ≤ 1 →
      Budget (M*h^q) (fun i => ‖smoothCoeff K W hd h t i * smoothCoeff K V hc h s i -
        smoothCoeff K Z he h (t+s) i‖) := by
  obtain ⟨A,hA,ha⟩ := H.combine hd hc he hw hv hz ((q+2)*2)
  obtain ⟨B,hB,hb⟩ := smooth_rapid V hc 8
  obtain ⟨F,hF,hf⟩ := smooth_rapid Z he 8
  have hL := cap_nonneg W hd
  refine ⟨2 * (A + √(A * (cap W hd * B + F)) / σ^2),by positivity,fun K hK h hh hu => ?_⟩
  refine summation_error hσ hK hh q _ (fun _ => norm_nonneg _) hA (fun i => ?_) hu (fun i => ?_)
  · have hm := ha K h hh
    rw [padded_product,← padded_sub] at hm
    refine (padded_scalar_bound (d:=fun j => smoothCoeff K W hd h t j *
      smoothCoeff K V hc h s j - smoothCoeff K Z he h (t+s) j) ?_ i).trans hm
    intro j
    rw [_root_.sub_apply,double_diagonal,smooth_diagonal,sub_smul]
  · refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity :
      0 ≤ (h * speed K i)^8)).trans ?_
    rw [add_mul,norm_mul,mul_assoc]
    exact add_le_add (mul_le_mul (scalar_cap W hd K h t i) (hb K h s i hh hu)
      (by positivity) hL) (hf K h (t+s) i hh hu)

end Polygon.Hexagon.Packet.Spectral.Window

