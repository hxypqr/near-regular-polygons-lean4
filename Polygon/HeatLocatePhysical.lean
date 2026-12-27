import Polygon.HeatLocateLower
import Polygon.HeatLocateScales
import Polygon.HeatLocateTriple

/-! # The separated three-scale test on arbitrary moving convex bodies -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Real Metric CornerRate
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

theorem three_limit {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R) : ThreeLimit R := by
  intro P K s h hs he
  let D := (Construction.standardGeometry hn hR CornerRate.Kernel.heat_diagonal
    Sector.classical_polygon).coefficients
  obtain ⟨ha,hp⟩ := area_perimeter_limit h
  obtain ⟨A,_,hA⟩ := corner_bounded h
  have hr : Tendsto (fun _ : ℕ => hausdorffDist R.pts R.pts) atTop (𝓝 0) := by
    simp
  obtain ⟨B,_,hB⟩ := corner_bounded (P:=fun _ => R) (K:=R) hr
  have hb : ∀ᶠ i in atTop, ∀ t : ℝ, 0 < t →
      |corner (P i) t| ≤ max A B ∧ |corner R t| ≤ max A B := by
    filter_upwards [hA,hB] with i hi hj t ht
    exact ⟨(hi t ht).trans (le_max_left _ _),(hj t ht).trans (le_max_right _ _)⟩
  obtain ⟨ha',hp',hc⟩ := separated_coefficients hs ha hp hb he
  apply rigid_coefficients hn hR D ha' hp'
  have ht := hc.add (D.quad.comp hs)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at ht
  by_contra! hbad
  obtain ⟨b,hlo,hhi⟩ := exists_between hbad
  obtain ⟨i,hi,hj⟩ := ((corner_upper hn hR h hs b hlo).and
    (ht.eventually (lt_mem_nhds hhi))).exists
  exact hi.not_ge hj.le

end Polygon.HeatSample
