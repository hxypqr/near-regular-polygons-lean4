import Polygon.OrbitHexWavePatchFixedMasks
import Polygon.OrbitHexWavePatchFixedSide
import Polygon.OrbitHexWavePatchPower

/-! A fixed finite layout for all marked deformations near the regular
hexagon. Only the half-planes of the corner operators change with the
polygon. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor

structure Layout where
  count : ℕ
  c : Fin count → Plane
  m : Fin count → FilterMask
  edge : Fin count → Fin 6

def Layout.Valid (A : Layout) (K : Body) (v : Fin 6 → Plane) (ρ : ℝ) : Prop :=
  (∀ i, (A.m i).InBall (A.c i) ρ) ∧
  (∀ p ∈ interior K.pts, ∑ i, (A.m i).f p = 1) ∧
  ∀ i, ∃ Q : Body, Q.pts = corner v (A.edge i) (A.c i) (3*ρ) ∧
    Agreement K Q (A.c i) (3*ρ)

theorem fixed {R : Body} (hn : 3 ≤ 6) (hR : Regular 6 R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Layout, ∀ᶠ p in 𝓝 (0 : space 6),
      A.Valid (body hn hR p) (displaced p) ρ := by
  obtain ⟨d,hd,hs⟩ := separated_uniform
  let ρ := d/4
  have hρ : 0 < ρ := by unfold ρ;positivity
  obtain ⟨n,c,m,hc,hm,ht⟩ := masks hn hR hρ
  choose e he using fun i => fixed_side hn hR (hc i) (r:=3*ρ) (d:=d)
    (by positivity) (by unfold ρ;linarith) hs.self_of_nhds
  refine ⟨ρ,hρ,⟨n,c,m,e⟩,?_⟩
  filter_upwards [ht,eventually_all.mpr he] with p hp hq using ⟨hm,hp,hq⟩

theorem moving_layout {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Layout, ∀ x : space 6,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
        A.Valid (moving hn hR x h s) (displaced (h • s • x)) ρ := by
  obtain ⟨ρ,hρ,A,hu⟩ := fixed hn hR
  refine ⟨ρ,hρ,A,fun x => ?_⟩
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
  unfold moving
  rw [smul_smul]
  exact he _ hm

def Layout.slice (A : Layout) (Q : Fin A.count → Body) {D : Cutoff} (hd : Away D)
    (h ρ t : ℝ) : Operators Ambient :=
  ∑ i, padded (Q i) (localCos (Q i) hd t h ρ) * (A.m i).multiplier

theorem Layout.Valid.power {A : Layout} {K : Body} {v : Fin 6 → Plane} {ρ : ℝ}
    (H : A.Valid K v ρ) (hρ : 0 < ρ) :
    ∃ Q : Fin A.count → Body, (∀ i, (Q i).pts = corner v (A.edge i) (A.c i) (3*ρ)) ∧
    ∀ {D : Cutoff} (hd : Away D) (h t : ℝ) (n : ℕ), |t| < ρ →
      restrictTo K (A.slice Q hd h ρ t ^ n) = travel K hd h ρ t ^ n := by
  obtain ⟨hm,ht,he⟩ := H
  choose Q hs hg using he
  let P : Resolution K v (3*ρ) ρ := ⟨A.count,A.c,A.m,Q,A.edge,hs,hg,hm,ht⟩
  exact ⟨Q,hs,fun hd h t n hu => P.power hd h t n hρ hρ (by linarith)⟩

end Polygon.Hexagon.Packet.Spectral.Charts
