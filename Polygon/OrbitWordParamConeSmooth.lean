import Polygon.OrbitWordParamConeBumps
import Polygon.OrbitWordParamConeCalibrated

/-! # Smooth positive masks for fixed-label sector models of the actual Dirichlet half wave -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff

variable {N k r : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}

structure Layout.Smooth (A : Layout N) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (A.m i).f
  support : ∀ i, HasCompactSupport (A.m i).f
  values : ∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (A.m i).f x = ↑y

theorem smooth_fixed (hN : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Layout N, A.Smooth ∧ ∀ᶠ p in 𝓝 (0 : space N),
      A.Valid (body hn hR p) (displaced p) ρ := by
  obtain ⟨d,hd,hs⟩ := separated_uniform hn
  let ρ := d/4
  have hρ : 0 < ρ := by unfold ρ;positivity
  obtain ⟨n,c,m,hc,hm,hf,hv,ht⟩ := smooth_masks hn hR hρ
  choose e he using fun i => fixed_side hN hn hR (hc i) (r:=3*ρ) (d:=d)
    (by positivity) (by unfold ρ;linarith) hs.self_of_nhds
  refine ⟨ρ,hρ,⟨n,c,m,e⟩,⟨fun i => (hf i).1,fun i => (hf i).2,hv⟩,?_⟩
  filter_upwards [ht,eventually_all.mpr he] with p hp hq
  exact ⟨hm,fun x hx => hp x (interior_subset hx),hq⟩

theorem smooth_setup (hN : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R) (hc : Away C)
    (B : CircuitFamily N r k) : ∃ S : Setup hn hR hc B, S.mesh.Smooth := by
  obtain ⟨D,H⟩ := surrounds (adjusted_away B hc)
  obtain ⟨ρ,hρ,A,hs,hP⟩ := smooth_fixed hN hn hR
  obtain ⟨n,hn'⟩ := exists_nat_gt (|B.L|/ρ)
  have h₀ : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hρ.le).trans_lt hn'
  refine ⟨⟨A,ρ,hρ,hP,n,B.L/n,?_,mul_div_cancel₀ _ h₀.ne',D,H⟩,hs⟩
  rw [abs_div,abs_of_pos h₀,div_lt_iff₀ h₀,mul_comm]
  exact (div_lt_iff₀ hρ).mp hn'

theorem smooth_hexagon (hn : 3 ≤ 6) (hR : Regular 6 R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Charts.Layout,
      (∀ i, ContDiff ℝ ∞ (A.m i).f ∧ HasCompactSupport (A.m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (A.m i).f x = ↑y) ∧
      ∀ᶠ p in 𝓝 (0 : space 6), A.Valid (body hn hR p) (displaced p) ρ := by
  obtain ⟨ρ,hρ,A,hs,hP⟩ := smooth_fixed (by decide : 5 ≤ 6) hn hR
  exact ⟨ρ,hρ,⟨A.count,A.c,A.m,A.edge⟩,fun i => ⟨hs.smooth i,hs.support i⟩,hs.values,hP⟩

end Polygon.Transfer.NormalForm.Sectors
