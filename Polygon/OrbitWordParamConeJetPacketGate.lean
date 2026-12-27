import Polygon.OrbitWordParamConeJetPacketCover
import Polygon.OrbitWordParamConeJetPacketLp
import Polygon.OrbitRouteMovingGate

/-! # Actual support of the final moving gate in a reflected disk -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}

open SchwartzMap Wall OrbitMark

lemma trim_scale (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 3*(h^reserve m*h^angleExponent m) < b*h^angleExponent m := by
  have ht : Tendsto (fun h : ℝ => h^reserve m) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (reserve_pos m).ne'] using
      ((Real.continuous_rpow_const (q:=reserve m) (reserve_pos m).le).continuousWithinAt
      (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < b/3 by positivity)),
    self_mem_nhdsWithin] with h hh h₀
  change h^reserve m < b/3 at hh
  change 0 < h at h₀
  rw [←mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

namespace Moving.GateMask

variable {C : ℕ → ℝ} {n : ℕ} [NeZero n] {z : space n} {i : Fin n}
    {K : Body} {x : Plane} {U : Set Plane} {e : Bool} {F : GateMask C}
    {g : 𝓢(Plane,ℂ)}

lemma trim_location (hh : h ∈ Ioc (0:ℝ) 1)
    (hr : 3*(h^reserve m*h^angleExponent m) < r)
    {u : Plane} (hu : u ∈ tsupport (trimmed (F.apply hh x g) m h)) :
    x+√h • u ∈ ball x r ∩ tsupport F.filter.f := by
  obtain ⟨h₁,h₂⟩ := trim_support _ _ _ hu
  constructor
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (sqrt_nonneg _)]
    apply lt_of_le_of_lt _ hr
    rw [←packetRadius_scale m hh.1,mul_left_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp h₁) (sqrt_nonneg _)
  have hx : u ∈ tsupport (F.zoom h x) :=
    tsupport_mul_subset_left (f:=F.zoom h x) (g:=⇑g) h₂
  exact tsupport_comp_subset_preimage F.filter.f
    (show Continuous (fun v : Plane => x+√h • v) by fun_prop) hx

lemma trim_folded (hh : h ∈ Ioc (0:ℝ) 1)
    (hr : 3*(h^reserve m*h^angleExponent m) < r) (hf : FoldedDisk z K i e x r)
    (hs : tsupport F.filter.f ⊆ U)
    (he : ∀ v, dist v (mirror z i e v) < 4*r → F.filter.f (mirror z i e v) = F.filter.f v) :
    ∀ u ∈ tsupport (trimmed (F.apply hh x g) m h), x+√h • u ∈ foldedSupport z i e K U := by
  intro u hu
  obtain ⟨hx,hy⟩ := trim_location hh hr hu
  refine hf.mem hx (hs hy) (fun hd => hs ?_)
  let p := x+√h • u
  let R := mirror z i e
  have hc : Continuous (fun v => dist v (R v)) := continuous_id.dist R.continuous
  have ht : (F.filter.f ∘ R) =ᶠ[𝓝 p] F.filter.f := by
    filter_upwards [(hc.tendsto p).eventually (gt_mem_nhds hd)] with v hv
    exact he v hv
  apply tsupport_comp_subset_preimage F.filter.f R.continuous
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (ht.symm.trans (notMem_tsupport_iff_eventuallyEq.mp h))) hy

end Moving.GateMask

end Polygon.Transfer.NormalForm.Sectors.Coherent
