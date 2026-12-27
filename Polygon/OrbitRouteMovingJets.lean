import Polygon.OrbitRouteMovingEven
import Polygon.OrbitWordParamConeJetAffine

/-! # All spatial derivatives of the moving masks are uniformly bounded -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.EvenFamily
open Filter Topology Metric Set OrbitMark
open scoped ContDiff
variable {n : ℕ} [NeZero n] {A : Layout n} {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} (G : EvenFamily hn hR A)

lemma restrict (z : space n) (i : Fin A.count) (x : Plane) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (G.m z i).f x‖ ≤
      ‖iteratedFDeriv ℝ j (fun a : space n × Plane => (G.m a.1 i).f a.2) (z,x)‖ := by
  let L : Plane →L[ℝ] space n × Plane :=
    (0 : Plane →L[ℝ] space n).prod (ContinuousLinearMap.id ℝ Plane)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one <| by
    intro v
    simp [L,Prod.norm_def]
  have ha (v : Plane) : (z,0)+L v = (z,v) := by simp [L,Prod.mk_add_mk]
  simpa only [ha] using affine_jet (x:=x)
    (f:=fun a : space n × Plane => (G.m a.1 i).f a.2) L hL (z,0)
    (by rw [ha];exact (G.smooth i).contDiffAt) j

lemma uniform_bound (hs : A.Smooth) (j : ℕ) (i : Fin A.count) :
    ∃ C : ℝ, ∀ z ∈ closedBall (0:space n) 1, ∀ x ∈ A.supports i,
      ‖iteratedFDeriv ℝ j (G.m z i).f x‖ ≤ C := by
  have ht := (isCompact_closedBall (0:space n) 1).prod
    (show IsCompact (A.supports i) from hs.support i)
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ j (fun a : space n × Plane => (G.m a.1 i).f a.2))
    ((G.smooth i).continuous_iteratedFDeriv (m:=j)
      (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).continuousOn
  exact ⟨C,fun z hz x hx => (G.restrict z i x j).trans (hC (z,x) ⟨hz,hx⟩)⟩

theorem gate_bound (hs : A.Smooth) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ᶠ z in 𝓝 (0:space n),
      ∀ j i x, ‖iteratedFDeriv ℝ j (G.m z i).f x‖ ≤ C j := by
  choose B hb using G.uniform_bound hs
  let C := fun j => ∑ i, |B j i|
  have hc (j) : 0 ≤ C j := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hc,?_⟩
  filter_upwards [G.supported,closedBall_mem_nhds (0:space n) zero_lt_one] with z hz ha j i x
  by_cases he : x ∈ A.supports i
  · exact (hb j i z ha x he).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f:=fun k => |B j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have ht : iteratedFDeriv ℝ j (G.m z i).f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => he (hz i (tsupport_iteratedFDeriv_subset j h))
  rw [ht,norm_zero]
  exact hc j

end Polygon.Transfer.NormalForm.Sectors.EvenFamily

