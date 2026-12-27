import Polygon.OrbitHexWavePatchPlateau
import Polygon.OrbitHexWavePatchCompare

/-! Construction of a compactly supported distance weight for a pair
of Dirichlet regions agreeing in an open ball. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Metric Set Capacity.Dirichlet Spectral
open scoped ContDiff

variable {K Q : Body} {c : Plane} {R r d : ℝ}

theorem difference {f g : Plane → ℝ} (hf : Trials.Smooth f) (hg : Trials.Smooth g)
    (h₁ : ∀ p, ‖fderiv ℝ f p‖ ≤ 1) (h₂ : ∀ p, ‖fderiv ℝ g p‖ ≤ 1)
    (hfi : ∀ p, dist p c ≤ R → f p = d) (hgo : ∀ p, r ≤ dist p c → g p = 0)
    (hr : r < R) (p : Plane) : ‖fderiv ℝ (f-g) p‖ ≤ 1 := by
  rw [fderiv_sub (hf.cd.differentiable (by simp) p) (hg.cd.differentiable (by simp) p)]
  by_cases h : dist p c < R
  · have he : f =ᶠ[𝓝 p] fun _ => d := by
      filter_upwards [closedBall_mem_nhds_of_mem (mem_ball.mpr h)] with x hx using
        hfi x (mem_closedBall.mp hx)
    rw [he.fderiv_eq,fderiv_const_apply,zero_sub,norm_neg]
    exact h₂ p
  have he : g =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show p ∈ (closedBall c r)ᶜ from fun h' => h ((mem_closedBall.mp h').trans_lt hr))] with x hx
    exact hgo x (le_of_not_gt fun hx' => hx (mem_closedBall.mpr hx'.le))
  rw [he.fderiv_eq,fderiv_const_apply,sub_zero]
  exact h₁ p

theorem bump_deriv (χ : ContDiffBump c) (x : Plane)
    (hx : Polygon.Strict.grad χ x ≠ 0) : χ.rIn ≤ dist x c ∧ dist x c ≤ χ.rOut := by
  constructor
  · by_contra! hp
    have he : (χ : Plane → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
      χ.eventuallyEq_one_of_mem_ball (mem_ball.mpr hp)
    apply hx
    rw [Polygon.Strict.grad,he.fderiv_eq,fderiv_const_apply,map_zero]
  · by_contra! hp
    have he : x ∉ tsupport (χ : Plane → ℝ) := by
      rw [χ.tsupport_eq]
      exact fun hh => hp.not_ge (mem_closedBall.mp hh)
    apply hx
    rw [Polygon.Strict.grad,fderiv_of_notMem_tsupport ℝ he,map_zero]

theorem geometry (agree : ∀ x, dist x c < R → (x ∈ interior K.pts ↔ x ∈ interior Q.pts))
    (hr : 0 < r) (hd : 0 < d) (he : r+d < R) :
    ∃ χ φ : Plane → ℝ, Shared K Q χ ∧ Layer χ φ d ∧
      (∀ x ∈ interior K.pts, φ x < d → χ x = 1) ∧
      (∀ x, dist x c ≤ r → φ x ≤ 0) := by
  obtain ⟨s,hs,hs'⟩ := exists_between he
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  let χ : ContDiffBump c := ⟨s,t,by linarith,ht⟩
  obtain ⟨S,hS,hK⟩ := K.compact.isBounded.subset_ball_lt t c
  obtain ⟨g,hg,hg',hgo,hgi⟩ := shell c (t:=d) hr (R:=s) (by rwa [abs_of_pos hd])
  obtain ⟨f,hf,hf',hfi⟩ := plateau c S hd
  refine ⟨χ,f-g,⟨⟨χ.contDiff,χ.hasCompactSupport⟩,?_⟩,
    ⟨⟨hf.cd.sub hg.cd,hf.cp.sub hg.cp⟩,difference hf hg hf' hg' hfi hgo (ht.trans hS),?_⟩,?_,?_⟩
  · intro x hx
    rw [χ.tsupport_eq] at hx
    exact agree x ((mem_closedBall.mp hx).trans_lt ht')
  · intro x hx
    obtain ⟨hi,ho⟩ := bump_deriv χ x hx
    rw [Pi.sub_apply,hfi x (ho.trans hS.le),hgo x hi,sub_zero]
  · intro x hx hp
    apply χ.one_of_mem_closedBall
    apply mem_closedBall.mpr
    by_contra! h
    rw [Pi.sub_apply,hfi x (mem_ball.mp (hK (interior_subset hx))).le,hgo x h.le,sub_zero] at hp
    exact lt_irrefl _ hp
  · intro x hx
    have hi := hgi x hx
    rw [abs_of_pos hd] at hi
    rw [Pi.sub_apply,hfi x (by linarith)]
    exact sub_nonpos.mpr hi.le

end Polygon.Hexagon.Packet.Energy.Patch
