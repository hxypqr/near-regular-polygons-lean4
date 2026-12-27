import Polygon.StrictRayleigh
import Polygon.CapacityCornerTraceBound

/-! A continuous representative of a planar convex Dirichlet function
has zero boundary values. Subtract any smooth interior trial. The trial
vanishes near the chosen boundary point, so the energy cost applies to
every residual. Density closes the argument. -/

noncomputable section
namespace Polygon.Strict
open Set Filter Metric MeasureTheory
open scoped Topology

theorem continuous_trace {K : Body} {z : Pair} (hz : z ∈ H0 K) {f : Plane → ℝ}
    (hf : ContinuousOn f K.pts) (he : ∀ᵐ p ∂volume, p ∈ interior K.pts → z.1 p = f p) :
    ∀ x ∈ frontier K.pts, f x = 0 := by
  intro x hx
  by_contra hne
  let a := f x / 2
  have ha : a ≠ 0 := div_ne_zero hne (by norm_num)
  have ha' : a^2 < a * f x := by
    unfold a
    nlinarith [sq_pos_of_ne_zero hne]
  have ht : ContinuousWithinAt (fun p => a * f p) K.pts x :=
    continuousWithinAt_const.mul (hf _ (K.compact.isClosed.frontier_subset hx))
  obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (ht.eventually (lt_mem_nhds ha'))
  obtain ⟨y,hy⟩ := K.inside
  obtain ⟨d,hd,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hy)
  let D := d^2 * size 1 * a^2
  let H := ‖(2:ℝ) • (x-y)‖^2
  have hc : IsClosed {w : Pair | D ≤ H * ‖(z-w).2‖^2} :=
    isClosed_le continuous_const (by fun_prop)
  have hc' : (tests K : Set Pair) ⊆ {w : Pair | D ≤ H * ‖(z-w).2‖^2} := by
    rintro _ ⟨u,hv,hs,rfl⟩
    have hw : pair hv ∈ H0 K := (tests K).le_topologicalClosure ⟨u,hv,hs,rfl⟩
    have hn : (tsupport u)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport u).isOpen_compl.mem_nhds (fun h => hx.2 (hs h))
    apply boundary_cost ((H0 K).sub_mem hz hw) hx hd hb (inter_mem hu hn)
    filter_upwards [he,Lp.coeFn_sub z.1 (pair hv).1,(scalar_mem hv).coeFn_toLp] with p hp hs' hv' hh
    change a^2 ≤ a * ((z.1 - (pair hv).1 : Scalar) p)
    have hv₀ : (pair hv).1 p = u p := hv'
    rw [hs',Pi.sub_apply,hp hh.2,hv₀,(Trials.away (u:=u) hh.1.2).1,sub_zero]
    exact (show a^2 < a * f p from hU ⟨hh.1.1,interior_subset hh.2⟩).le
  have h : D ≤ H * ‖(z-z).2‖^2 := closure_minimal hc' hc hz
  have hp : 0 < D := mul_pos (mul_pos (sq_pos_of_pos hd) (size_pos zero_lt_one)) (sq_pos_of_ne_zero ha)
  simp only [sub_self,Prod.snd_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  exact hp.not_ge h

theorem continuous_extension {K : Body} {z : Pair} (hz : z ∈ H0 K) {f : Plane → ℝ}
    (hf : ContinuousOn f K.pts) (he : ∀ᵐ p ∂volume, p ∈ interior K.pts → z.1 p = f p) :
    ∃ G : Plane → ℝ, Continuous G ∧ ∀ᵐ p ∂volume, G p = z.1 p := by
  classical
  have ht := continuous_trace hz hf he
  refine ⟨K.pts.piecewise f (fun _ => 0),
    continuous_piecewise ht (by rwa [K.compact.isClosed.closure_eq]) continuousOn_const,?_⟩
  filter_upwards [he,vanish hz] with p hp hv
  by_cases h : p ∈ interior K.pts
  · rw [piecewise_eq_of_mem _ _ _ (interior_subset h),hp h]
  rw [hv h]
  by_cases h' : p ∈ K.pts
  · rw [piecewise_eq_of_mem _ _ _ h',ht p ⟨subset_closure h',h⟩]
  rw [piecewise_eq_of_notMem _ _ _ h']

end Polygon.Strict
