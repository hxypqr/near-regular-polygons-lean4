import Polygon.BridgeGroundLocalWall
import Polygon.BridgeGroundMirror

/-! # Agreement of the global continuation with each local odd reflection -/

noncomputable section
namespace Polygon
namespace Strict.Helm
open Set Real Filter Topology Metric
open scoped RealInnerProductSpace

variable {K : Body} {x : Plane}

lemma prolong_equal (K : Body) (f : Plane → ℝ) : EqOn (prolong K f) f K.pts := by
  intro y hy
  exact if_pos hy

lemma wall_patch {f : Plane → ℝ} (hf : ∀ y ∉ interior K.pts, f y = 0) (hx : x ∈ K.pts)
    (hn : x ∉ K.pts.extremePoints ℝ) (ho : x ∉ interior K.pts) :
    ∃ (e : Plane ≃ᵢ Plane) (r : ℝ), 0 < r ∧ Function.Involutive e ∧ e x = x ∧
      (∀ y ∈ frontier K.pts, y ∈ ball x r → e y = y) ∧
      prolong K f =ᶠ[𝓝 x] (fun p => f p - f (e p)) := by
  obtain ⟨v,hv,hs,ht⟩ := local_half_plane hx hn ho
  let e := wallEquiv x hv
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp ht
  have hb (p : Plane) (hp : p ∈ ball x r) (hd : ⟪v,p⟫ < ⟪v,x⟫) : p ∈ interior K.pts := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [isOpen_ball.mem_nhds hp,
      (isOpen_lt (show Continuous (fun q : Plane => ⟪v,q⟫) by fun_prop)
        continuous_const).mem_nhds hd] with q hq hq'
    exact hh q hq hq'.le
  have hu (p : Plane) (hp : p ∈ interior K.pts) : ⟪v,p⟫ < ⟪v,x⟫ := by
    have hsur : Function.Surjective (Contact.dot v) := by
      intro a
      refine ⟨a • v,?_⟩
      rw [Contact.dot_eval,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
    have he := ((Contact.dot v).isOpenMap_of_finiteDimensional hsur).mapsTo_interior
      (show MapsTo (Contact.dot v) K.pts (Iic ⟪v,x⟫) from fun _ h => hs _ h) hp
    rw [interior_Iic] at he
    exact he
  refine ⟨e,r,hr,mirror_involutive hv x,mirror_center v x,?_,?_⟩
  · intro y hy hy'
    have he : ⟪v,y⟫ = ⟪v,x⟫ := le_antisymm (hs y (K.compact.isClosed.frontier_subset hy))
      (not_lt.mp (fun h => hy.2 (hb y hy' h)))
    change mirror v x y = y
    simp [mirror,offset,he]
  have hm : Tendsto (wallPoint v x) (𝓝 x) (𝓝 x) := by
    have hc : Continuous (wallPoint v x) := by unfold wallPoint offset; fun_prop
    simpa [wallPoint,offset] using hc.tendsto x
  filter_upwards [ht,hm.eventually ht] with p hp hm'
  change prolong K f p = f p - f (mirror v x p)
  by_cases hy : p ∈ K.pts
  · have he : mirror v x p ∉ interior K.pts := by
      intro h
      have hw := mirror_offset hv x p
      unfold offset at hw
      linarith [hu _ h,hs p hy]
    rw [prolong_equal K f hy,hf _ he,sub_zero]
  have hd : 0 ≤ offset v x p := (sub_pos.mpr (lt_of_not_ge (mt hp hy))).le
  have hw : wallPoint v x p ∈ K.pts := hm' (sub_eq_zero.mp (wallPoint_offset hv x p)).le
  rw [prolong,if_neg hy,closest_eq_wallPoint hs hv hd hw,
    hf p (fun h => hy (interior_subset h)),zero_sub]
  congr 2
  unfold wallPoint mirror
  module

end Strict.Helm
end Polygon
