import Polygon.OrbitHexWaveSchedule
import Polygon.OrbitHexWaveGeneral
import Polygon.OrbitHexWaveTraceError

/-! # Exact path expansion and trace norm errors at arbitrary circuit order -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Spectral
attribute [local instance] Hexagon.Packet.Spectral.pathFinite

variable {n r k d : ℕ} [NeZero n] [NeZero r] {R : Body}
    {hn : 3 ≤ n} {hR : Regular n R} {C : Cutoff} {x : space n}

def adjusted (B : CircuitFamily n r k) {C : Cutoff} (hc : Away C) : Cutoff :=
  (RealBand.reweight B.order hc).choose

lemma adjusted_chi (B : CircuitFamily n r k) (hc : Away C) (ρ : ℝ) :
    (adjusted B hc).chi 3 ρ = C.chi r ρ :=
  (RealBand.reweight B.order hc).choose_spec.2 ρ

lemma adjusted_away (B : CircuitFamily n r k) (hc : Away C) : Away (adjusted B hc) :=
  (RealBand.reweight B.order hc).choose_spec.1

def domain (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (h s : ℝ) :=
  OrbitFactor.body hn hR (h • s • x)

/-- Any finite schedule of genuine spatial partitions works. The number of
terms in each class and the schedule may depend on both small parameters. -/
structure Schedule (B : CircuitFamily n r k) (d : ℕ) where
  stops : ℝ → ℝ → List Step
  duration : ∀ h s, time (stops h s) = B.L
  assign : ∀ h s, Hexagon.Packet.Spectral.Paths (stops h s) → Fin k ⊕ Fin d

namespace Schedule
variable {B : CircuitFamily n r k} (S : Schedule B d) (hn : 3 ≤ n) (hR : Regular n R)
    (hc : Away C) (x : space n)

def block (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ p : Hexagon.Packet.Spectral.Paths (S.stops h s) with S.assign h s p = i,
    word (domain hn hR x h s) (adjusted B hc) h (S.stops h s) p

theorem split {h : ℝ} (hh : 0 < h) (s : ℝ) :
    B.unscaled C hn hR h (s • x) =
      (∑ i, S.block hn hR hc x (.inl i) h s) +
      ∑ i, S.block hn hR hc x (.inr i) h s := by
  have he := Finset.sum_fiberwise Finset.univ (S.assign h s)
    (word (domain hn hR x h s) (adjusted B hc) h (S.stops h s))
  rw [Fintype.sum_sum_type] at he
  refine Eq.trans ?_ he.symm
  rw [sum_words _ _ hh,S.duration,bandTrace_U]
  unfold CircuitFamily.unscaled
  apply tsum_congr
  intro i
  rw [kernel,adjusted_chi]
  rfl
end Schedule

open OrbitFactor Metric

lemma lower_slope (hn : 3 ≤ n) (hR : Regular n R) (x : space n) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      σ ≤ spectralSlope (domain hn hR x h s) := by
  let z := fun t : ℝ => spectralSlope (body hn hR (t • x))
  have hz : ContinuousAt z 0 := by
    have hu : ContinuousAt (fun t : ℝ => area (body hn hR (t • x))) 0 :=
      (area_path_smooth hn hR x).continuousAt
    exact continuousAt_const.div (continuousAt_const.mul hu)
      (mul_ne_zero (by norm_num) (area_pos _).ne')
  have hp : 0 < z 0 := spectralSlope_pos _
  obtain ⟨δ,hδ,hD⟩ := Metric.mem_nhds_iff.mp (hz.eventually
    (eventually_gt_nhds (show z 0/2 < z 0 by linarith)))
  refine ⟨z 0/2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono
    nhdsWithin_le_nhds] with h hh hu s hs
  change 0 < h at hh
  have hlt : h*s ∈ ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hh.le hs.1)]
    exact (mul_le_of_le_one_right hh.le hs.2).trans_lt hu
  rw [domain,smul_smul]
  exact (show z 0/2 < z (h*s) from hD hlt).le

/-- The two extra powers are the cost of the finite spectral band. -/
def OperatorError (hn : 3 ≤ n) (hR : Regular n R) (C : Cutoff) (x : space n)
    (q : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ A : Operators (Mass (domain hn hR x h s)),
      ‖A‖ ≤ M*h^(q+2) ∧ f h s = bandTrace _ C h A

theorem OperatorError.rate {q : ℝ} {f : ℝ → ℝ → ℂ} (H : OperatorError hn hR C x q f) :
    Rate q f := by
  obtain ⟨M,hM⟩ := H
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨B,hB⟩ := C.band.compact.isCompact.bddAbove
  have hb (t) (ht : C.band.weight t ≠ 0) : t ≤ B := hB (subset_tsupport _ ht)
  refine ⟨B^2 * M * (chiBound C).choose / σ,?_⟩
  filter_upwards [hM,hK,self_mem_nhdsWithin] with h ha hs hh s hs'
  change 0 < h at hh
  obtain ⟨A,hA,he⟩ := ha s hs'
  rw [he]
  refine (bandTrace_bound hh hσ (hs s hs') hb A).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hA (chiBound C).choose_spec.1)
      (by positivity : 0 ≤ B^2/(σ*h^2))).trans (le_of_eq ?_)
  rw [Real.rpow_add hh,Real.rpow_two]
  field_simp

end Polygon.Transfer.NormalForm
