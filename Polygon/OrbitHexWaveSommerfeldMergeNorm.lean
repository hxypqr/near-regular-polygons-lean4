import Polygon.OrbitHexWaveSommerfeldMerge

/-! Two consecutive time slabs can be merged uniformly in the domain.
The merged aperture only needs to capture the sum of the two times. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Tail Transfer NormalForm.Cone

variable {C D E : Cutoff} {W V Z : Slab} {t s : ℝ}

theorem Merge.combine (H : Merge D C E) (hd : Away D) (hc : Away C) (he : Away E)
    (hw : W.Captures t) (hv : V.Captures s) (hz : Z.Captures (t+s)) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h →
      ‖padded K (smooth K W hd h t) * padded K (smooth K V hc h s) -
        padded K (smooth K Z he h (t+s))‖ ≤ M*h^q := by
  obtain ⟨A,hA,ha⟩ := rapid_smooth hw hd q
  obtain ⟨B,hB,hb⟩ := rapid_smooth hv hc q
  obtain ⟨F,hF,hf⟩ := rapid_smooth hz he q
  let L := (chiBound D).choose
  have hL : 0 ≤ L := (chiBound D).choose_spec.1
  have hp := cap_nonneg V hc
  refine ⟨A * cap V hc + L * B + F,by positivity,fun K h hh => ?_⟩
  rw [padded_product,← padded_sub]
  refine (padded_bound _ _).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U K (t+s) * band K E h) _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (hf K h hh)
  rw [← H.wave]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((U K t * band K D h) * smooth K V hc h s) _).trans ?_
  rw [← sub_mul,← mul_sub,add_mul,mul_right_comm A,mul_assoc L]
  apply add_le_add
  · refine (norm_mul_le (smooth K W hd h t - U K t * band K D h) (smooth K V hc h s)).trans ?_
    rw [norm_sub_rev (smooth K W hd h t)]
    exact (mul_le_mul (ha K h hh) (smooth_norm V hc K h s)
      (norm_nonneg (smooth K V hc h s)) (by positivity))
  · refine (norm_mul_le (U K t * band K D h) (smooth K V hc h s - U K s * band K C h)).trans ?_
    rw [norm_sub_rev (smooth K V hc h s)]
    have hU : ‖U K t * band K D h‖ ≤ L := (norm_mul_le (U K t) (band K D h)).trans
      ((mul_le_of_le_one_left (norm_nonneg (band K D h)) (U_bound K t)).trans (band_norm K D h))
    exact (mul_le_mul hU (hb K h hh) (norm_nonneg (U K s * band K C h - smooth K V hc h s)) hL)

lemma combine_square (hd : Away D) (hw : W.Captures t) (hz : Z.Captures (t+t)) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h →
      ‖padded K (smooth K W hd h t) * padded K (smooth K W hd h t) -
        padded K (smooth K Z (boost_away hd 1) h (t+t))‖ ≤ M*h^q :=
  (merge_outer D).combine hd hd (boost_away hd 1) hw hw hz q

lemma combine_inner (H : Surrounds D C) (hc : Away C)
    (hw : W.Captures t) (hz : Z.Captures (t+t)) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h : ℝ), 0 < h →
      ‖padded K (smooth K W H.away h t) * padded K (smooth K W hc h t) -
        padded K (smooth K Z hc h (t+t))‖ ≤ M*h^q :=
  (merge_inner H).combine H.away hc hc hw hw hz q

end Polygon.Hexagon.Packet.Spectral.Window

