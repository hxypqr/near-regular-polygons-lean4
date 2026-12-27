import Polygon.BridgeGroundExtension
import Polygon.CapacityHelmLipschitz

/-! # Global Lipschitz continuity of the actual heat-normalized eigenfunctions -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open MeasureTheory Real Filter Topology Set Tail.Physical
open scoped RealInnerProductSpace NNReal

variable (K : Body) (j : ℕ)

theorem modePair_all : Strict.Weak K (modePair K j) (eigen K j) := by
  intro y hy
  have hc : IsClosed {p : Strict.Pair | ⟪(modePair K j).2,p.2⟫ =
      eigen K j * ⟪(modePair K j).1,p.1⟫} := isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (show (Strict.tests K : Set Strict.Pair) ⊆ _ from
    fun z hz => modePair_weak K j z hz) hc hy

theorem pointMode_outside {x : Plane} (hx : x ∉ interior K.pts) : pointMode K j x = 0 := by
  let D := (Classical.choice (evolution K)).rows
  change D.mode j x = 0
  rw [Rows.mode,D.coeff_eq j one_pos]
  have he (y : Plane) : killed K 1 x y = 0 := by
    have hs : survives K 1 y x = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => hx ?_
      have h := hp endpoint
      have hz : pin (Construction.planar p) endpoint = 0 := by
        change Construction.planar p endpoint -
          (1:ℝ) • Construction.planar p endpoint = 0
        simp
      rwa [hz,show endpoint.val = 1 from rfl,one_smul,smul_zero,add_zero,
        add_comm,sub_add_cancel] at h
    rw [killed_symm]
    simp [killed,hs]
  simp [he]

theorem continuous_identify {f : Plane → ℝ} (hf : Continuous f)
    (he : ⇑(modePair K j).1 =ᵐ[volume] f) : f = pointMode K j := by
  have hv : EqOn f (fun _ => 0) K.ptsᶜ := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ K.compact.isClosed.isOpen_compl
      hf.continuousOn continuousOn_const
    apply (ae_restrict_iff' K.compact.measurableSet.compl).mpr
    filter_upwards [he,Strict.vanish (modePair_H0 K j)] with p hp hz hy
    exact hp.symm.trans (hz (fun h => hy (interior_subset h)))
  obtain ⟨B,hB⟩ := K.compact.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ y, ‖f y‖ ≤ max B 0 := by
    intro y
    by_cases hy : y ∈ K.pts
    · exact (hB y hy).trans (le_max_left _ _)
    rw [hv hy,norm_zero]
    exact le_max_right _ _
  funext x
  by_cases hx : x ∈ interior K.pts
  · apply tendsto_nhds_unique (initial_limit K hx hf.measurable hf.continuousAt hb)
    have ht : Tendsto (fun t : ℝ => exp (-t*eigen K j) * pointMode K j x)
        (𝓝[>] (0:ℝ)) (𝓝 (pointMode K j x)) := by
      have hc : Continuous (fun t : ℝ => exp (-t*eigen K j) * pointMode K j x) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    let D := (Classical.choice (evolution K)).rows
    change _ * D.mode j x = _
    rw [← D.pointwise j ht,D.coeff_eq j ht]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    exact congrArg (killed K t x y * ·) hy
  rw [pointMode_outside K j hx]
  exact hv.closure hf continuous_const (by rw [closure_compl]; exact hx)

theorem pointMode_lipschitz : ∃ L : ℝ≥0, LipschitzWith L (pointMode K j) := by
  obtain ⟨L,hL⟩ := Strict.weak_lipschitz |eigen K j| ‖(modePair K j).1‖
  obtain ⟨g,hg,he⟩ := hL (modePair_H0 K j) (modePair_all K j) le_rfl le_rfl
  rw [← continuous_identify K j hg.continuous he]
  exact ⟨L,hg⟩

theorem pointMode_continuous : Continuous (pointMode K j) :=
  (pointMode_lipschitz K j).choose_spec.continuous

end CornerRate.Kernel
end Polygon
