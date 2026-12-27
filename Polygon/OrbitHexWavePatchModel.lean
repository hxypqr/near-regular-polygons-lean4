import Polygon.OrbitHexWavePatchPartition
import Polygon.OrbitHexWavePatchWedge

/-! Uniform reduction to capped sectors on every small moving hexagon.
This is an exact operator equality on the ambient L² space. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor
open scoped Classical

variable {n : ℕ} {K : Body} {v : Fin 6 → Plane} {R r δ : ℝ}

theorem padded_resolve (m : Fin n → FilterMask)
    (hm : ∀ p ∈ interior K.pts, ∑ i, (m i).f p = 1) (T : Operators (Mass K)) :
    padded K T = ∑ i, padded K T * (m i).multiplier := by
  ext1 x
  rw [_root_.sum_apply]
  change padded K T x = ∑ i, padded K T ((m i).multiplier x)
  rw [← map_sum,padded_apply,padded_apply]
  let y := fun i => (m i).multiplier x
  have he : (closed K).orthogonalProjectionOnto x =
      (closed K).orthogonalProjectionOnto (∑ i, y i) := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [projected_ae K x,projected_ae K (∑ i, y i),
      Lp.coeFn_fun_finsetSum Finset.univ y,ae_all_iff.mpr
        (show ∀ i, ∀ᵐ p ∂volume, y i p = (m i).f p * x p from fun i => (m i).clip_ae x)]
      with p hp hq ha hb
    rw [hp,hq]
    by_cases h : p ∈ interior K.pts
    · simp only [if_pos h,ha,hb,← Finset.sum_mul,hm p h,one_mul]
    rw [if_neg h,if_neg h]
  rw [he]

structure Resolution (K : Body) (v : Fin 6 → Plane) (R r : ℝ) where
  count : ℕ
  c : Fin count → Plane
  m : Fin count → FilterMask
  Q : Fin count → Body
  edge : Fin count → Fin 6
  shape : ∀ i, (Q i).pts = corner v (edge i) (c i) R
  agree : ∀ i, Agreement K (Q i) (c i) R
  small : ∀ i, (m i).InBall (c i) r
  total : ∀ p ∈ interior K.pts, ∑ i, (m i).f p = 1

theorem Corners.resolve (G : Corners K v R) (hr : 0 < r) :
    Nonempty (Resolution K v R r) := by
  obtain ⟨n,c,m,hc,hm,ht⟩ := partition K hr
  choose Q edge hs hg using fun i => G (c i) (hc i)
  exact ⟨⟨n,c,m,Q,edge,hs,hg,hm,ht⟩⟩

theorem Resolution.formula (P : Resolution K v R r) {C : Cutoff} (hc : Away C) (h t : ℝ)
    (hr : 0 < r) (hd : 0 < δ) (ht : r+(|t|+δ) ≤ R) :
    padded K (localCos K hc t h δ) =
      ∑ i, padded (P.Q i) (localCos (P.Q i) hc t h δ) * (P.m i).multiplier := by
  rw [padded_resolve P.m P.total]
  exact Finset.sum_congr rfl fun i _ => (P.agree i).padded_local (P.small i) hr hd ht hc h

theorem moving_resolution {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : space 6, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      Nonempty (Resolution (moving hn hR x h s) (displaced (h • s • x)) (3*ρ) ρ) := by
  obtain ⟨R,hR',hu⟩ := corners hn hR
  refine ⟨R/3,by positivity,fun x => ?_⟩
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t • x) := by fun_prop
    simpa using h.continuousAt (x:=(0:ℝ)) |>.tendsto
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff_ball.mp (ht.eventually hu)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds]
    with h hh hb s hs
  change 0 < h at hh
  have hm : h*s ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hh.le hs.1)]
    exact (mul_le_of_le_one_right hh.le hs.2).trans_lt hb
  rw [show 3*(R/3) = R by ring]
  unfold moving
  rw [smul_smul]
  exact (he _ hm).resolve (by positivity)

end Polygon.Hexagon.Packet.Spectral.Charts
