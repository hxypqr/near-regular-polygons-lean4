import Polygon.OrbitWordParamDuhamel
import Polygon.BridgeGroundActual
import Polygon.CapacityGreen

/-! # Positive Dirichlet Laplace modes for the scheduled half-wave -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

variable (K : Body) (j : ℕ)

/-- Turn a real whole-plane source into its complex Dirichlet mass component. -/
def project (g : Strict.Scalar) : Mass K :=
  (closed K).orthogonalProjectionOnto (Complex.ofRealCLM.compLp g)

lemma basis_ae :
    ∀ᵐ x ∂volume, includeMass K (basis K j) x = ↑(pointMode K j x) := by
  filter_upwards [basis_mass K j,pointMode_ae K j] with x hx he
  rw [hx,he]

lemma projection (g : Strict.Scalar) :
    ⟪basis K j,project K g⟫_ℂ = ↑(⟪(modePair K j).1,g⟫_ℝ) := by
  rw [project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    L2.inner_def,L2.inner_def,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [basis_ae K j,modePair_ae K j,Complex.ofRealCLM.coeFn_compLp g]
    with x hb he hg
  change ⟪includeMass K (basis K j) x,_⟫_ℂ = _
  rw [hb,he,hg]
  simp [RCLike.inner_apply]

lemma project_mode : project K (modePair K j).1 = basis K j := by
  rw [project,modePair_scalar,basis_apply]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (unit K j)

lemma calibrated :
    speed K j ^ 2 = eigen K j ∧ ‖(modePair K j).1‖ = 1 ∧
      ‖(modePair K j).2‖ = speed K j := by
  have h : ‖(modePair K j).1‖ = 1 := (Tail.Physical.on_mass K).norm_eq_one j
  have he := modePair_all K j _ (modePair_H0 K j)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h,one_pow,mul_one] at he
  refine ⟨sq_sqrt (eigen_nonneg K j),h,?_⟩
  rw [speed,← he,sqrt_sq (norm_nonneg _)]

theorem weak (z : Strict.Pair) (hz : z ∈ Strict.H0 K) :
    ⟪z.2,(modePair K j).2⟫_ℝ = speed K j^2 * ⟪z.1,(modePair K j).1⟫_ℝ := by
  rw [real_inner_comm,real_inner_comm _ z.1,(calibrated K j).1]
  exact modePair_all K j z hz

theorem smooth {x : Plane} (hx : x ∈ K.pts) (hn : x ∉ K.pts.extremePoints ℝ) :
    ContDiffAt ℝ ∞ (SideKernel.extended K j) x :=
  Strict.Helm.prolong_smooth (modePair_H0 K j) (modePair_all K j) (pointMode_continuous K j)
    (modePair_ae K j) (eigen_nonneg K j) hx hn

lemma trace_zero {x : Plane} (hx : x ∈ frontier K.pts) :
    SideKernel.extended K j x = 0 :=
  (Strict.Helm.prolong_equal K _ (K.compact.isClosed.frontier_subset hx)).trans
    (pointMode_outside K j hx.2)

/-- Pointwise Helmholtz extends from the interior to the whole open side.
The continuation is the odd reflection, not the zero extension in L². -/
theorem helmholtz {x : Plane} (hx : x ∈ K.pts) (hn : x ∉ K.pts.extremePoints ℝ) :
    - Strict.lap (SideKernel.extended K j) x =
      speed K j ^ 2 * SideKernel.extended K j x := by
  let f := SideKernel.extended K j
  have hd : ContDiffAt ℝ 2 f x := (smooth K j hx hn).of_le (by decide)
  have hl : ContinuousAt (Strict.lap f) x :=
    Strict.Local.cont_lap (U:={p | ContDiffAt ℝ 2 f p}) (fun _ h => h) x hd
  haveI : (𝓝[interior K.pts] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,
      K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
    exact subset_closure hx
  rw [(calibrated K j).1]
  have hm : Tendsto (fun p => eigen K j * f p) (𝓝[interior K.pts] x) (𝓝 (eigen K j * f x)) :=
    (continuousAt_const.mul hd.continuousAt).continuousWithinAt
  refine tendsto_nhds_unique (hl.neg.continuousWithinAt (s:=interior K.pts))
    (hm.congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin, (hd.eventually (by simp)).filter_mono
    (nhdsWithin_le_nhds (s:=interior K.pts))] with y hy hdy
  change eigen K j * f y = - Strict.lap f y
  rw [Strict.local_helmholtz (modePair_H0 K j) (modePair_weak K j)
    (SideKernel.extension K j).represents hy hdy,neg_mul,neg_neg]

end DirichletMode

end Polygon.Transfer.NormalForm
