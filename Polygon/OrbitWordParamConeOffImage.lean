import Polygon.OrbitWordParamConeAvoid

/-! # Off-arrival physical time tests with arbitrary-order decay -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector CornerRate.Angle.Sommerfeld
namespace Slab
variable {W : Slab} {L : ℝ}

lemma action_later (J : Sector.Test) {D : ℝ} (hD : J.hi ≤ D) (F : ℝ → ℝ) :
    J.action (launch D F) = 0 := by
  unfold Sector.Test.action
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet J.span from measurableSet_Ioc)]
    with t ht
  have hh : t ∉ Ioi D := not_lt.mpr (ht.2.trans hD)
  simp only [launch,indicator_of_notMem hh,Complex.ofReal_zero,mul_zero,Pi.zero_apply]

structure Separated (W : Slab) (S : Finset ℤ) (L : ℝ) (x : Rays) : Prop where
  positive : 0 < x.1.1
  visible_gap : ∀ j, visible x j → j ∈ S ∧ (distanceAt x j ≤ L ∨ W.hi ≤ distanceAt x j)

theorem separated_rapid (S : Finset ℤ) (hL : L < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Rays, W.Separated S L x → ∀ h p T : ℝ,
      |p/h|^j * ‖W.reflected x h p T‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := W.direct_rapid hL j
  refine ⟨S.card*C,by positivity,fun x hx u p T => ?_⟩
  let U := CornerRate.Angle.Geometric.sheets (π/x.1.1) (π*x.1.2/x.1.1)
  let D := fun i => imageDistance x.2.1 x.2.2 (imageAngle x.1.1 x.1.2 i)
  let F := fun i => (W.test u p T).action (CornerRate.Angle.Sommerfeld.geometricWave (D i))
  classical
  let V := U.filter (visible x)
  have hV : V ⊆ S := fun i hi => (hx.visible_gap i (Finset.mem_filter.mp hi).2).1
  have he : W.reflected x u p T = ∑ i ∈ V, F i := by
    rw [reflected,Test.action_primary]
    unfold V
    rw [Finset.sum_filter]
    simp only [visible,angleAt,imageAngle_eq hx.positive,U,F,D]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ |p/u|^j)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ C ?_).trans ?_
  · intro i hi
    have hd : D i ≤ L ∨ W.hi ≤ D i := by
      unfold D
      rw [imageAngle_eq hx.positive]
      exact (hx.visible_gap i (Finset.mem_filter.mp hi).2).2
    rcases hd with hd|hd
    · exact h (D i) ⟨sqrt_nonneg _,hd⟩ u p T
    have he : F i = 0 := action_later (W.test u p T) hd (direct (D i))
    rw [he,norm_zero,mul_zero]
    exact hC
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hV) hC

theorem off_image {x : Rays} (h : Avoids x T) (hw : 0 < x.1.1)
    (hr : 0 < x.2.1) (hs : 0 < x.2.2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∃ U ∈ 𝓝 x, ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
        |p/h|^j * ‖W.reflected z h p t‖ ≤ C := by
  obtain ⟨S,ρ,hρ,hg⟩ := h.gap hw hr hs
  refine ⟨ρ,hρ,fun W hl hh => ?_⟩
  let U := {z | W.Separated S (T-ρ) z}
  have hu : U ∈ 𝓝 x := by
    change ∀ᶠ z in 𝓝 x, z ∈ U
    filter_upwards [hg] with z hz
    refine ⟨hz.1,fun j hj => ?_⟩
    obtain ⟨hj,hd⟩ := hz.2.2.2.2 j hj
    refine ⟨hj,?_⟩
    rcases lt_abs.mp hd with h'|h'
    · right;linarith
    · left;linarith
  exact ⟨U,hu,fun j => separated_rapid S hl j⟩

theorem before_corner {x : Rays} (h : Avoids x T) (hw : 0 < x.1.1)
    (hr : 0 < x.2.1) (hs : 0 < x.2.2) (ht : T < x.2.1+x.2.2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∃ U ∈ 𝓝 x, ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
        |p/h|^j * ‖W.lagged z h p t‖ ≤ C := by
  obtain ⟨ρ,hρ,hg⟩ := off_image h hw hr hs
  let d := min ρ (x.2.1+x.2.2-T)
  have hd : 0 < d := lt_min hρ (sub_pos.mpr ht)
  have hd₁ : d ≤ ρ := min_le_left ..
  have hd₂ : d ≤ x.2.1+x.2.2-T := min_le_right ..
  refine ⟨d,hd,fun W hl hh => ?_⟩
  obtain ⟨U,hU,hu⟩ := hg W (by linarith) (by linarith)
  let V := {z : Rays | z ∈ U ∧ 0 < z.1.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ W.hi < z.2.1+z.2.2}
  have hV : V ∈ 𝓝 x := by
    have h₁ : Continuous (fun z : Rays => z.2.1+z.2.2) := by fun_prop
    have hh' : W.hi < x.2.1+x.2.2 := by linarith
    obtain ⟨S,r,_,hr⟩ := h.gap hw hr hs
    change ∀ᶠ z in 𝓝 x, z ∈ V
    filter_upwards [hU,hr,(h₁.tendsto x).eventually (eventually_gt_nhds hh')] with z hz hh ht
    exact ⟨hz,hh.1,hh.2.1,hh.2.2.1,ht⟩
  refine ⟨V,hV,fun j => ?_⟩
  obtain ⟨C,hC,hc⟩ := hu j
  refine ⟨C,hC,fun z hz u p t => ?_⟩
  obtain ⟨hz,h₁,h₂,h₃,ht⟩ := hz
  rw [lagged,Test.action_retarded _ h₁ h₂ h₃,diffractiveWave,
    action_later (W.test u p t) ht.le,add_zero]
  exact hc z hz u p t

end Slab


end Polygon.Transfer.NormalForm.Cone
