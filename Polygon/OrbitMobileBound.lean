import Polygon.OrbitMobileAtlas

/-! # Uniform bounds for stationary coefficients on a moving atlas

One small positive scale in the uniform stationary estimate suffices to
bound the leading term. The physical integral at that scale has an
integrable majorant in the original volume-preserving frame. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory OrbitMark OrbitFactor
open Longitudinal CornerPlan Hexagon.Packet
open Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P}

namespace Mesh.Center
variable {c : Y.Center} {U : c.Box} {x : space n} {a : c.Symbol}

/-- The same integrable function dominates all the amplitudes in the
closed half-slab. The bound is independent of the physical phase. -/
theorem Smooth.majorant (ha : c.Smooth U a) :
    ∃ g : Variables c.S.degree → ℝ, Integrable g ∧
      ∀ h ∈ Icc (0:ℝ) (U.δ/2), ∀ s ∈ Icc (0:ℝ) 1, ∀ v,
        ‖a (h,s) (c.F v)‖ ≤ g v := by
  let J := Icc (0:ℝ) (U.δ/2) ×ˢ Icc (0:ℝ) 1
  have hJ : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun z : (ℝ × ℝ) × Variables c.S.degree => a z.1 (c.F z.2))
      (J ×ˢ U.K) := by
    intro z hz
    exact (ha.1 _ (slab_small U.pos hz.1) _).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (hJ.prod U.compact).exists_bound_of_continuousOn hc
  refine ⟨U.K.indicator (fun _ => B),
    (integrable_indicator_iff U.compact.measurableSet).mpr
      (integrableOn_const U.compact.measure_lt_top.ne),?_⟩
  intro h hh s hs v
  by_cases hv : v ∈ U.K
  · rw [indicator_of_mem hv]
    exact hB ((h,s),v) ⟨⟨hh,hs⟩,hv⟩
  have hz : a (h,s) (c.F v) = 0 := by
    by_contra he
    exact hv (ha.2 (h,s) (slab_small U.pos ⟨hh,hs⟩) (subset_tsupport _ he))
  rw [indicator_of_notMem hv,hz,norm_zero]

theorem Smooth.fixed_scale (ha : c.Smooth U a) {h : ℝ} (hh : h ∈ Icc (0:ℝ) (U.δ/2)) :
    ∃ M : ℝ, ∀ (x : space n), ∀ s ∈ Icc (0:ℝ) 1, ‖c.mass x a h s‖ ≤ M := by
  obtain ⟨g,hg,hg'⟩ := ha.majorant
  let d := c.J.card
  let k := c.S.degree
  let z := (√h:ℂ)⁻¹^d * ((↑(2*π*h):ℂ)^(k+1))⁻¹
  refine ⟨‖z‖ * ∫ v, g v,?_⟩
  intro x s hs
  let φ := Y.slotPhase c.S c.w c.V c.J c.l (h • s • x)
  let f := fun v => phase (φ v / h) * a (h,s) v
  have hp : MeasurePreserving c.F := frame_preserving c.V c.A.entering c.located.unit
  have he : ‖∫ v, f v‖ ≤ ∫ v, g v := by
    rw [← hp.integral_comp' f]
    apply norm_integral_le_of_norm_le hg
    filter_upwards with v
    simp only [f,norm_mul,norm_phase,one_mul]
    exact hg' h hh s hs v
  unfold mass physicalMass
  rw [← mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg z)

/-- Every valid chart has bounded leading integrals on the whole marked
segment, including both endpoints. -/
theorem Valid.lead_bound (hv : c.Valid U x) (ha : c.Smooth U a) :
    ∃ M : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ‖c.lead U x a s‖ ≤ M := by
  obtain ⟨B,hB⟩ := hv a ha
  obtain ⟨h,hh,hp,hδ⟩ := (hB.and
    ((show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos U.pos))))).exists
  obtain ⟨D,hD⟩ := ha.fixed_scale ⟨hp.le,hδ.le⟩
  let q := (c.order:ℝ)/2
  have hq : 0 < h^(q-1) := Real.rpow_pos_of_pos hp _
  refine ⟨(D + B * h^q) / h^(q-1),?_⟩
  intro s hs
  rw [le_div_iff₀ hq,mul_comm,← Real.norm_of_nonneg hq.le,← norm_smul]
  have he := norm_sub_rev (h^(q-1) • c.lead U x a s) (c.mass x a h s)
  have hb : ‖h^(q-1) • c.lead U x a s - c.mass x a h s‖ ≤ B * h^q :=
    he.le.trans (hh s hs)
  exact (norm_le_norm_sub_add (h^(q-1) • c.lead U x a s) (c.mass x a h s)).trans
    ((add_le_add hb (hD x s hs)).trans_eq (add_comm _ _))

theorem Valid.mass_rate (hv : c.Valid U x) (ha : c.Smooth U a) :
    Rate ((c.order:ℝ)/2-1) (c.mass x a) := by
  obtain ⟨B,hB⟩ := hv.lead_bound ha
  let q := (c.order:ℝ)/2-1
  have hl : Rate q (fun h s => h^q • c.lead U x a s) := by
    refine ⟨B,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h) s hs
    have hq := (Real.rpow_pos_of_pos hp q).le
    rw [norm_smul,Real.norm_of_nonneg hq,mul_comm]
    exact mul_le_mul_of_nonneg_right (hB s hs) hq
  have he := (hv a ha).lower (show q ≤ (c.order:ℝ)/2 by unfold q; linarith)
  simpa only [q,sub_add_cancel] using he.add hl

end Mesh.Center

theorem Mesh.atlas_bounded (Y : Mesh P) (x : space n) :
    ∃ U : ∀ c : Y.Center, c.Box, ∀ c : Y.Center, c.Valid (U c) x ∧
      ∀ a : c.Symbol, c.Smooth (U c) a →
        ∃ M : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ‖c.lead (U c) x a s‖ ≤ M := by
  obtain ⟨U,hU⟩ := Y.atlas x
  exact ⟨U,fun c => ⟨hU c,fun _ ha => (hU c).lead_bound ha⟩⟩

end Polygon.Transfer.NormalForm.Sectors
