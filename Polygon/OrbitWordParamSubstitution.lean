import Polygon.OrbitWordParamModels
import Polygon.OrbitWordParamSteps

/-! # Exact control of replacing short propagators before classifying spatial paths -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Spectral
open scoped InnerProductSpace
attribute [local instance] Hexagon.Packet.Spectral.pathFinite

lemma bandTrace_sub (K : Body) (C : Cutoff) {h : ℝ} (hh : 0 < h)
    (A B : Operators (Mass K)) :
    bandTrace K C h (A - B) = bandTrace K C h A - bandTrace K C h B := by
  obtain ⟨N,hN⟩ := band_finite K C hh
  simp only [bandTrace_fin K C N hN,_root_.sub_apply,inner_sub_right,
    sum_sub_distrib]

variable {n k r d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C : Cutoff} {x : space n} {B : CircuitFamily n r k}

abbrev ShortTime (hn : 3 ≤ n) (hR : Regular n R) (x : space n) :=
  (h s : ℝ) → LocalStep (domain hn hR x h s)

namespace Schedule

variable (S : Schedule B d) (A : ShortTime hn hR x) (hc : Away C)

def substituted (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ p : Hexagon.Packet.Spectral.Paths (S.stops h s) with S.assign h s p = i,
    bandTrace (domain hn hR x h s) (adjusted B hc) h ((A h s).factors (S.stops h s) p)

lemma sum_substituted {h : ℝ} (hh : 0 < h) (s : ℝ) :
    (∑ i, S.substituted A hc (.inl i) h s) +
    (∑ i, S.substituted A hc (.inr i) h s) =
      bandTrace (domain hn hR x h s) (adjusted B hc) h ((A h s).product (S.stops h s)) := by
  have he := sum_fiberwise univ (S.assign h s)
    (fun p => bandTrace (domain hn hR x h s) (adjusted B hc) h ((A h s).factors (S.stops h s) p))
  rw [Fintype.sum_sum_type] at he
  exact he.trans (by rw [← bandTrace_sum _ _ hh,LocalStep.resolution])

def defectTrace (h s : ℝ) :=
  B.unscaled C hn hR h (s • x) -
    ((∑ i, S.substituted A hc (.inl i) h s) + ∑ i, S.substituted A hc (.inr i) h s)

lemma defectTrace_eq {h : ℝ} (hh : 0 < h) (s : ℝ) :
    S.defectTrace A hc h s = bandTrace (domain hn hR x h s) (adjusted B hc) h
      (Hexagon.Packet.Spectral.U _ (time (S.stops h s)) - (A h s).product (S.stops h s)) := by
  rw [defectTrace,S.sum_substituted A hc hh,bandTrace_sub _ _ hh,bandTrace_U,S.duration]
  apply congrArg (fun z : ℂ => z - bandTrace (domain hn hR x h s) (adjusted B hc) h ((A h s).product (S.stops h s)))
  unfold CircuitFamily.unscaled
  apply tsum_congr
  intro i
  rw [Hexagon.Packet.kernel,adjusted_chi]
  rfl

def Accurate : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    (A h s).total (S.stops h s) ≤ M * h^(target r+2)

theorem accurate_exact (hn : 3 ≤ n) (hR : Regular n R) (x : space n) :
    S.Accurate (hn:=hn) (hR:=hR) (x:=x)
      (fun h s => LocalStep.exactStep (domain hn hR x h s)) := by
  refine ⟨0,le_rfl,Eventually.of_forall (fun h s _ => ?_)⟩
  rw [zero_mul,LocalStep.total_exact]

theorem residual (H : S.Accurate A) :
    OperatorError hn hR (adjusted B hc) x (target r) (S.defectTrace A hc) := by
  obtain ⟨M,hM,hA⟩ := H
  refine ⟨Real.exp M * M,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h ha hh hu s hs
  change 0 < h at hh
  refine ⟨_,?_,S.defectTrace_eq A hc hh s⟩
  have ht : 0 ≤ target r + 2 := by unfold target; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hl := (ha s hs).trans
    (mul_le_of_le_one_right hM (Real.rpow_le_one hh.le hu.le ht))
  rw [mul_assoc]
  exact ((A h s).stability (S.stops h s)).trans
    (mul_le_mul (Real.exp_le_exp.mpr hl) (ha s hs) ((A h s).total_nonneg _) (Real.exp_pos _).le)

end Schedule

end Polygon.Transfer.NormalForm
