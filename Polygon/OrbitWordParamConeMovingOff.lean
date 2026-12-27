import Polygon.OrbitWordParamConeFinitePolar

/-! # Fixed spatial neighborhoods for off-arrival estimates in moving physical sectors -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Tail.Fan Sectors Construction Tangential
namespace Slab
variable {n : ℕ} [NeZero n] {x y : Plane}

lemma center_dist (z : space n) (i : Fin n) (x y : Plane) :
    dist (centerFrame z i x) (centerFrame z i y) = dist x y := by
  rw [centerFrame,Spectral.Region.polarFrame,Spectral.Region.polarFrame,
    dist_eq_norm,←map_sub,LinearIsometry.norm_map,sub_sub_sub_cancel_right,dist_eq_norm]

lemma center_continuous (hn : 3 ≤ n) (i : Fin n) (x : Plane) :
    ContinuousAt (fun z : space n => centerFrame z i x) 0 := by
  let f := fun p : ℝ × Plane => xy (Tangential.face p.1 p.2) (tangent p.1 p.2)
  have hf : Continuous f := by
    simp only [f,xy,tangent,Tangential.face,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  have he (z : space n) : centerFrame z i x = f (theta z i,x-point (i+1) z) := by
    unfold centerFrame Spectral.Region.polarFrame f
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [frame,xy_zero,xy_one]
  simp_rw [he]
  exact hf.continuousAt.comp ((theta_continuous hn i).prodMk
    (continuousAt_const.sub (point_smooth (i+1)).continuousAt))

def PhysicalOff (i : Fin n) (x y : Plane) (T : ℝ) :=
  PhysicalDecay (Tail.Fan.delta (0:space n) i) (centerFrame 0 i x) (centerFrame 0 i y) T

theorem PhysicalOff.moving {i : Fin n} (H : PhysicalOff i x y T) (hn : 3 ≤ n)
    {R : Body} (hR : Regular n R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0 : space n),
        ∀ x' ∈ Metric.closedBall x d, ∀ y' ∈ Metric.closedBall y d, ∀ h p t : ℝ,
          |p/h|^j * ‖(W.test h p t).weakKernel (Tail.Fan.delta z i)
            (centerFrame z i x') (centerFrame z i y')‖ ≤ C := by
  obtain ⟨ρ,hρ,hw⟩ := H
  refine ⟨ρ,hρ,fun W hl hh => ?_⟩
  obtain ⟨d,hd,he⟩ := hw W hl hh
  have hp := half_pos hd
  refine ⟨d/2,hp,fun j => ?_⟩
  obtain ⟨C,hC,hc⟩ := he j
  refine ⟨C,hC,?_⟩
  filter_upwards [normal_data hn hR,
    (delta_analytic hn i).continuousAt.tendsto (Metric.closedBall_mem_nhds _ hd),
    (center_continuous hn i x).tendsto (Metric.closedBall_mem_nhds _ hp),
    (center_continuous hn i y).tendsto (Metric.closedBall_mem_nhds _ hp)]
    with z hz hδ hx hy x' hx' y' hy'
  refine hc _ hδ (hz.gap _) _ ?_ _ ?_
  · apply Metric.mem_closedBall.mpr
    refine (dist_triangle _ (centerFrame z i x) _).trans ?_
    rw [center_dist]
    exact (add_le_add (Metric.mem_closedBall.mp hx') (Metric.mem_closedBall.mp hx)).trans_eq
      (add_halves d)
  · apply Metric.mem_closedBall.mpr
    refine (dist_triangle _ (centerFrame z i y) _).trans ?_
    rw [center_dist]
    exact (add_le_add (Metric.mem_closedBall.mp hy') (Metric.mem_closedBall.mp hy)).trans_eq
      (add_halves d)

lemma off_of_distance (i : Fin n) (ht : T < dist x y) : PhysicalOff i x y T :=
  before_distance _ (by rw [center_dist];exact ht)

end Slab


end Polygon.Transfer.NormalForm.Cone
