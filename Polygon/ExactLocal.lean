import Polygon.Generation
import Polygon.CutResponse
import Polygon.Packing
import Polygon.Inradius

/-! For exact spectra identify the compact limit by heat coefficients,
then apply local finite-cluster control at discrepancy zero. -/
noncomputable section
open Set Metric Filter Topology
namespace Polygon
open Selection

theorem iso_localize {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    (A : ErosionInputs n R) (hs : Scaling) (hi : Inradius) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ P K, gap P R < ε → eigen P = eigen K → gap K R < r := by
  by_contra! h
  choose P K hp he hk using fun i => h (step i) (step_pos i)
  have hl := spectral_continuity hs (approaches_of_lt hp)
  obtain ⟨ρ,hρ,hb⟩ := hi (eigen R 0 + 1)
  obtain ⟨D,hd⟩ := diameter_of_area hρ (disk (diam R.pts + 2 + 1))
  have ev : ∀ᶠ i in atTop, eigen (K i) 0 ≤ eigen R 0 + 1 ∧ diam (K i).pts ≤ D := by
    filter_upwards [(hl 0).eventually (gt_mem_nhds (lt_add_one _)),
      step_lim.eventually (gt_mem_nhds zero_lt_one)] with i hfirst hsmall
    have hbound : eigen (K i) 0 ≤ eigen R 0 + 1 := by rw [← he i]; exact hfirst.le
    exact ⟨hbound, hd _ ((area_of_iso A (he i)).symm.trans_le
      (area_upper (P i) (near_diameter ((hp i).trans hsmall)))) (hb _ hbound)⟩
  obtain ⟨W,φ,hφ,hw⟩ := select hi K _ _ ev
  have iso : eigen W = eigen R := by
    funext j
    refine tendsto_nhds_unique (spectral_continuity hs hw j) ?_
    refine ((hl j).comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun i => ?_)
    exact congrFun (he (φ i)) j
  have hc := regular_unique hn hR A W iso
  unfold Approaches at hw
  obtain ⟨i,hlt⟩ := (hw.eventually (gt_mem_nhds hr)).exists
  exact (hk (φ i)).not_gt (lt_of_le_of_lt (gap_congr_right _ hc) hlt)

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem rigidity_of_clusters (hn : 3 ≤ n) (hR : Regular n R)
    (S : SpectrumFacts) (A : ErosionInputs n R) (hs : Scaling) (hi : Inradius)
    (D : Chart n R E) (sep : Separated D) (cuts : D.CutLimits) : Rigidity n R := by
  obtain ⟨s, C, J, hs', _, _, localBound⟩ := D.finite_local S cuts
  obtain ⟨r, hr, hsep⟩ := sep
  obtain ⟨u, hu, hq⟩ := D.close_uniform hr
  obtain ⟨ε, hε, hloc⟩ := iso_localize hn hR A hs hi (lt_min hs' hu)
  refine ⟨min ε (min r s), lt_min hε (lt_min hr hs'), ?_⟩
  intro P K hP hp he
  obtain ⟨h0,h1⟩ := lt_min_iff.mp hp
  obtain ⟨hk,hku⟩ := lt_min_iff.mp (hloc P K h0 he)
  obtain ⟨hrp,hsp⟩ := lt_min_iff.mp h1
  have hc := localBound P K hP hsp hk 0 le_rfl (fun j _ => by simp [he])
  rw [mul_zero, Chart.cost] at hc
  have hl := D.loss_nonneg S K
  have hnz := norm_nonneg (D.p (D.Q K) - D.p P)
  have hz : loss D.Q K = 0 := by linarith
  have hz' : D.p (D.Q K) = D.p P := sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
  obtain ⟨e, he'⟩ := hsep P _ hP (D.polygon K) hrp (hq K hku) hz'
  exact ⟨e, he'.trans (S.strict (D.encloses K) (sub_eq_zero.mp hz).symm)⟩

end Polygon
