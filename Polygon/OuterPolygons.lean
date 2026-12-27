import Polygon.Enclosure
import Polygon.Placement

/-! Convergence of the actual outer polygons, with marked contact data. -/
noncomputable section
namespace Polygon.Contact
open Real Tangential Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {R : Body}

omit [NeZero n] in
lemma normal_unit (i : Fin n) : ‖normal n i‖ = 1 := ray_norm zero_le_one _

theorem convergence (hn : 3 ≤ n) {K : ℕ → Body} (p : ∀ k, Plan n (K k) R)
    (hd : Tendsto (fun k => hausdorffDist (K k).pts R.pts) atTop (𝓝 0)) :
    (∀ i, Tendsto (fun k => (p k).w i) atTop (𝓝 (normal n i))) ∧
    (∀ i, Tendsto (fun k => (p k).z i) atTop (𝓝 (apothem n • normal n i))) ∧
    (∀ i, Tendsto (fun k => (p k).vertices i) atTop (𝓝 (vertex n i))) ∧
    ∀ᶠ k in atTop, Frame (p k).w (p k).offset (p k).vertices ∧
      ((p k).outer hn).pts = region (p k).w (p k).offset ∧
      ∀ i, (p k).z i ∈ (K k).pts := by
  let ε := fun k => 2 * hausdorffDist (K k).pts R.pts
  have hl : Tendsto ε atTop (𝓝 0) := by simpa using hd.const_mul 2
  have ha := (geom hn).2.2.2
  have he : ∀ᶠ k in atTop, ε k < apothem n := hl.eventually (gt_mem_nhds ha)
  have hw (i) : Tendsto (fun k => (p k).w i) atTop (𝓝 (normal n i)) := by
    have ht : Tendsto (fun k => √(4 * ε k / apothem n)) atTop (𝓝 0) := by
      simpa using ((hl.const_mul 4).div_const (apothem n)).sqrt
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
    filter_upwards [he] with k hk
    obtain ⟨d,hw,_⟩ := (p k).near hk i
    have hp : 0 ≤ ε k := mul_nonneg (by norm_num) hausdorffDist_nonneg
    rw [hw,dist_eq_norm,le_sqrt (norm_nonneg _) (by positivity),le_div_iff₀ ha,mul_comm]
    exact d.deviation
  have hz (i) : Tendsto (fun k => (p k).z i) atTop (𝓝 (apothem n • normal n i)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hl
    filter_upwards [he] with k hk
    obtain ⟨d,_,hz⟩ := (p k).near hk i
    rw [hz,dist_eq_norm,← sub_smul,norm_smul,normal_unit,mul_one,Real.norm_eq_abs]
    exact d.radial
  have hb (i) : Tendsto (fun k => (p k).offset i) atTop (𝓝 (apothem n)) := by
    have h := (hw i).inner (𝕜 := ℝ) (hz i)
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,normal_unit,one_pow,mul_one] at h
    exact h
  obtain ⟨hv,hf⟩ := persistence hw hb (transverse hn) (reference_frame hn)
  refine ⟨hw,hz,hv,?_⟩
  filter_upwards [hf,he] with k h hk
  refine ⟨h,((p k).spec hn).2.2 h, fun i => ?_⟩
  obtain ⟨d,_,hz'⟩ := (p k).near hk i
  rw [hz']
  exact d.contact

def align (K R : Body) := (gap_attained K R).choose

def marked (hn : 3 ≤ n) (hR : Regular n R) (K : Body) :=
  plan hn hR (place K (align K R))

def Q (hn : 3 ≤ n) (hR : Regular n R) (K : Body) :=
  place ((marked hn hR K).outer hn) (align K R).symm

theorem Q_polygon (hn : 3 ≤ n) (hR : Regular n R) (K : Body) :
    NGon n (Q hn hR K) := ((marked hn hR K).spec hn).1.place_body _

theorem Q_encloses (hn : 3 ≤ n) (hR : Regular n R) (K : Body) :
    K.pts ⊆ (Q hn hR K).pts := by
  intro x hx
  exact ⟨_, ((marked hn hR K).spec hn).2.1 (mem_image_of_mem (align K R) hx),
    (align K R).symm_apply_apply x⟩

theorem Q_close (hn : 3 ≤ n) (hR : Regular n R) {K : ℕ → Body} (h : Approaches K R) :
    Approaches (Q hn hR ∘ K) R := by
  let p := fun k => marked hn hR (K k)
  have hd : Tendsto (fun k => hausdorffDist (place (K k) (align (K k) R)).pts R.pts)
      atTop (𝓝 0) :=
    (show Tendsto _ _ _ from h).congr (fun k => (gap_attained (K k) R).choose_spec.symm)
  obtain ⟨_,_,hv,he⟩ := convergence hn p hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ∀ᶠ k in atTop, ∀ i, dist ((p k).vertices i) (vertex n i) < ε/2 :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hv i) _ (half_pos hε)
  filter_upwards [hc,he] with k hk he'
  rw [dist_zero_right,Real.norm_of_nonneg (gap_nonneg _ _)]
  apply lt_of_le_of_lt (gap_le _ _ (align (K k) R))
  change hausdorffDist (align (K k) R '' (place ((p k).outer hn)
    (align (K k) R).symm).pts) R.pts < ε
  rw [place_cancel,he'.2.1,he'.1.hull hn,hR.2]
  exact (hull_bound _ _ (half_pos hε).le (fun i => (hk i).le)).trans_lt (half_lt_self hε)

theorem outer_polygons {n : ℕ} (hn : 3 ≤ n) (hR : Regular n R) :
    ∃ q : Body → Body, (∀ K, NGon n (q K)) ∧ (∀ K, K.pts ⊆ (q K).pts) ∧
    ∀ {K}, Approaches K R → Approaches (q ∘ K) R := by
  letI : NeZero n := ⟨by omega⟩
  exact ⟨Q hn hR,Q_polygon hn hR,Q_encloses hn hR,Q_close hn hR⟩

end Polygon.Contact
