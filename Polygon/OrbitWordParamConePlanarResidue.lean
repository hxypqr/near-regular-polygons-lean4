import Polygon.OrbitWordParamConeArrivals

/-! # Uniform replacement by planar kernels at all simultaneous arrival times -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector CornerRate.Angle.Sommerfeld

namespace Slab
variable {x : Rays} {W : Slab}

def planar (W : Slab) (D h p t : ℝ) : ℂ :=
  (W.test h p t).action (geometricWave D)

def echoes (W : Slab) (A : Finset ℤ) (x : Rays) (h p t : ℝ) : ℂ :=
  ∑ i ∈ A, W.planar (distanceAt x i) h p t

lemma reflected_eq (W : Slab) (hw : 0 < x.1.1) (h p t : ℝ) :
    W.reflected x h p t = W.echoes (lit x) x h p t := by
  classical
  rw [reflected,Test.action_primary,echoes,lit,Finset.sum_filter]
  simp only [visible,angleAt,imageAngle_eq hw,planar,distanceAt]

lemma planar_residue (A S : Finset ℤ) {L : ℝ} (hL : L < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Rays, 0 < x.1.1 → A ⊆ lit x →
      (∀ i, visible x i → i ∈ S ∧ (i ∉ A → distanceAt x i ≤ L ∨ W.hi ≤ distanceAt x i)) →
      ∀ h p t : ℝ, |p/h|^j * ‖W.reflected x h p t - W.echoes A x h p t‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := W.direct_rapid hL j
  refine ⟨S.card*C,by positivity,fun x hw hv hg u p t => ?_⟩
  have hs : lit x \ A ⊆ S := fun i hi =>
    (hg i ((mem_lit hw i).mp (Finset.mem_sdiff.mp hi).1)).1
  rw [W.reflected_eq hw,echoes,echoes,← Finset.sum_sdiff_eq_sub hv]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ |p/u|^j)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ C ?_).trans ?_
  · intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    rcases (hg i ((mem_lit hw i).mp hi)).2 hn with hd|hd
    · exact h (distanceAt x i) ⟨sqrt_nonneg _,hd⟩ u p t
    have he : W.planar (distanceAt x i) u p t = 0 :=
      action_later (W.test u p t) hd (direct (distanceAt x i))
    rw [he,norm_zero,mul_zero]
    exact hC
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hs) hC

lemma planar_sheet (hw : 0 < x.1.1) (hπ : x.1.1 < π) (hr : 0 < x.2.1) (hs : 0 < x.2.2)
    (hT : 0 < T) (ht : x.2.1+x.2.2 ≠ T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U ∈ 𝓝 x,
      (∀ z ∈ U, ∀ i ∈ arrivals x T, visible z i ∧ T/2 < distanceAt z i ∧
        distanceAt z i < 2*T) ∧
      ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ → ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ U, ∀ h p t : ℝ,
          |p/h|^j * ‖W.lagged z h p t - W.echoes (arrivals x T) z h p t‖ ≤ C := by
  rcases lt_or_gt_of_ne ht with hl|hl
  · have he : arrivals x T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hv,he⟩ := (mem_arrivals hw i).mp hi
      exact ((image_short hr hs hv).trans hl).ne he
    obtain ⟨ρ,hρ,U,hU,h⟩ := uniform_after hw hπ hr hs hl
    refine ⟨ρ,hρ,U,hU,by simp [he],fun W h₀ h₁ j => ?_⟩
    simpa only [echoes,he,Finset.sum_empty,sub_zero] using h W h₀ h₁ j
  obtain ⟨S,ρ,hρ,hg⟩ := nonarrival_gap hl.ne' hw hr hs
  have hc : Continuous (fun z : Rays => z.2.1+z.2.2) := by fun_prop
  obtain ⟨U,hU,h⟩ := eventually_iff_exists_mem.mp
    ((stable_arrivals hw hT).and (hg.and ((hc.tendsto x).eventually (eventually_gt_nhds hl))))
  refine ⟨ρ,hρ,U,hU,fun z hz => (h z hz).1,fun W h₀ h₁ j => ?_⟩
  obtain ⟨C,hC,he⟩ := planar_residue (arrivals x T) S h₀ j
  refine ⟨C,hC,fun z hz u p t => ?_⟩
  obtain ⟨ha,⟨hw,hr,hs,ht,hg⟩,hl⟩ := h z hz
  rw [abs_of_pos (sub_pos.mpr hl)] at ht
  rw [lagged,Test.action_retarded _ hw hr hs,CornerRate.Angle.Sommerfeld.diffractiveWave,
    action_later (W.test u p t) (D:=z.2.1+z.2.2) (show W.hi ≤ _ by linarith),add_zero]
  refine he z hw (fun i hi => (mem_lit hw i).mpr (ha i hi).1) ?_ u p t
  intro i hi
  refine ⟨(hg i hi).1,fun ha => ?_⟩
  rcases lt_abs.mp ((hg i hi).2 ha) with h|h
  · right;linarith
  left;linarith

end Slab


end Polygon.Transfer.NormalForm.Cone
