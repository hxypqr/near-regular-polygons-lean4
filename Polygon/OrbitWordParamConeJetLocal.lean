import Polygon.OrbitWordParamConeJetThicken

/-! # Removing the propagation phase on full open charts -/


noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} {V : Bool → Set Rays} {P : Bool → X → Rays}


def exactAmplitude (W : Slab) (P : Bool → X → Rays) (h p t : ℝ) (x : X) :=
  (phase (p/h*(arrival P x-t)))⁻¹ *
    (W.lagged (P false x) h p t - W.lagged (P true x) h p t)

open Metric in
theorem strict_amplitude_local (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    {x : X} (hp : ∀ b, P b x ∈ V b)
    (hs : ∀ᶠ v in 𝓝 x, ∀ b, ContDiffAt ℝ ∞ (P b) v)
    (hr : ∀ v, (P true v).2 = (P false v).2)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ v in 𝓝 x, ∀ h p t : ℝ, 0 < h → h ≤ 1 → ε ≤ |p| →
      ContDiffAt ℝ ∞ (W.exactAmplitude P h p t) v ∧
      ‖iteratedFDeriv ℝ j (W.exactAmplitude P h p t) v‖ ≤ M := by
  obtain ⟨L,hL,hl⟩ := exists_between hw
  choose U hU hu using fun b => (H b).thicken_to (hp b) hL
  have he : ∀ᶠ v in 𝓝 x, ∀ b, P b v ∈ U b :=
    eventually_all.mpr (fun b => (hs.self_of_nhds b).continuousAt (hU b))
  obtain ⟨a,ha,hv⟩ := nhds_basis_closedBall.mem_iff.mp (he.and hs)
  have hc := isCompact_closedBall x a
  obtain ⟨A,R,-,hA,hR,h⟩ := strict_retarded_pair (P:=P) hu (W:=W) (by rwa [sub_zero]) hc
    (fun b _ hy => (hv hy).1 b) (fun b _ hy => (hv hy).2 b) (fun _ _ => hr _)
  obtain ⟨M,hM,hm⟩ := (Jet.fixed hc (hA 0)).bound j
  obtain ⟨B,hB,hb⟩ := (hR 0).scaled_bound 0 j
  refine ⟨M+B/ε,by positivity,?_⟩
  filter_upwards [ball_mem_nhds x ha] with y hy v p t hh hh' hp
  have hq := div_ne_zero (abs_pos.mp (hε.trans_le hp)) hh.ne'
  have h' : W.exactAmplitude P v p t =ᶠ[𝓝 y] A 0 + Jet.scaled (R 0) 0 (p/v) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [exactAmplitude,h 0 z (ball_subset_closedBall hz) v p t hq,inv_mul_cancel_left₀
      (show phase (p/v*(arrival P z-t)) ≠ 0 from Complex.exp_ne_zero _)]
    simp only [symbol,Nat.zero_add,Finset.range_one,Finset.sum_singleton,
      pow_zero,one_mul,Pi.add_apply,Jet.scaled,Pi.smul_apply,smul_eq_mul]
  have hy' := ball_subset_closedBall hy
  have h₁ := hA 0 y hy'
  have h₂ := (hR 0).scaled_smooth 0 (p/v) hy'
  refine ⟨(h₁.add h₂).congr_of_eventuallyEq h',?_⟩
  rw [(h'.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds,
    iteratedFDeriv_add_apply (contDiffAt_infty.mp h₁ j) (contDiffAt_infty.mp h₂ j)]
  refine (norm_add_le ..).trans (add_le_add (hm 0 _ hy') ?_)
  have hc' : ε ≤ |p/v| := by
    rw [abs_div,abs_of_pos hh,le_div_iff₀ hh]
    exact (mul_le_of_le_one_right hε.le hh').trans hp
  have hb' := hb (p/v) y hy'
  rw [pow_one] at hb'
  rw [le_div_iff₀ hε,mul_comm]
  exact (mul_le_mul_of_nonneg_right hc' (norm_nonneg _)).trans hb'


end Polygon.Transfer.NormalForm.Cone.Slab
