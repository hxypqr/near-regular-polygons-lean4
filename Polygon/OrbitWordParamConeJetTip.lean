import Polygon.OrbitWordParamConeJetWall

/-! # First-order substitution of the actual principal amplitude in all spatial norms -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}

def tipResidual (W : Slab) (i : Fin N) (h p t : ℝ) (v : SceneDomain N) :=
  (phase (p/h*(cornerTime v.1 i v.2.1 v.2.2-t)))⁻¹ *
    (wallKernel W i v.1 v.2.1 v.2.2 h p t - tipFront W i v.2.1 v.2.2 v.1 h p t)

lemma tipResidual_eq {W : Slab} {A : ℕ → SceneDomain N → ℂ} (hA : A 0 = vertexLead W i)
    (h p t : ℝ) : tipResidual W i h p t = wallError W i A 0 h p t := by
  funext v
  simp only [tipResidual,wallError,Slab.symbol,Nat.zero_add,Finset.range_one,Finset.sum_singleton,
    pow_zero,one_mul,hA,tipFront,vertexLead]
  rw [mul_sub,inv_mul_cancel_left₀
      (show phase (p/h*(cornerTime v.1 i v.2.1 v.2.2-t)) ≠ 0 from Complex.exp_ne_zero _)]

theorem tip_replacement (hn : 3 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts)
    (hl : ∀ b, Legal (readings i x y (0:space N) b).1) :
    let u : SceneDomain N := (0,x,y)
    let T := cornerTime (0:space N) i x y
    ∀ᶠ d in 𝓝 (0:ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-d < W.lo →
      (∀ v ∈ closedBall u ρ, ContDiffAt ℝ ∞ (vertexLead W i) v) ∧
      ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ h p t : ℝ, 0 < h → ε ≤ |p| → ∀ v ∈ ball u ρ,
          ContDiffAt ℝ ∞ (tipResidual W i h p t) v ∧
          ‖iteratedFDeriv ℝ j (tipResidual W i h p t) v‖ ≤ M*h := by
  intro u T
  filter_upwards [wall_symbol hn G hx hy hl] with d hd
  obtain ⟨ρ,hρ,he⟩ := hd
  refine ⟨ρ,hρ,fun W hw => ?_⟩
  obtain ⟨A,hA,ha,hb⟩ := he W hw
  refine ⟨by rw [← hA];exact ha 0,fun ε hε j => ?_⟩
  obtain ⟨M,hM,hm⟩ := hb 0 j
  refine ⟨M/ε,by positivity,fun h p t hh hp v hv => ?_⟩
  have hq := div_ne_zero (abs_pos.mp (hε.trans_le hp)) hh.ne'
  rw [tipResidual_eq hA]
  obtain ⟨hs,hb'⟩ := hm h p t hq v hv
  rw [pow_one,abs_div,abs_of_pos hh] at hb'
  have he' := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hh.le)
    (norm_nonneg (iteratedFDeriv ℝ j (wallError W i A 0 h p t) v))).trans hb'
  refine ⟨hs,?_⟩
  field_simp at he' ⊢
  exact he'

end Polygon.Transfer.NormalForm.Sectors
