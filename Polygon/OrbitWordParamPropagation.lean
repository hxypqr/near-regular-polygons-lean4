import Polygon.OrbitWordParamWindowIntegral
import Polygon.OrbitHexWaveGeneral

/-! # Assembling general-order window contributions into the unnormalized trace -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n : ℕ} [NeZero n]

open scoped SchwartzMap

variable {D : Circuit n (m+1)} {C : Cutoff} {L : ℝ} {x : space n}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {k : ℕ}

def StrictWindow (D : Circuit n (m+1)) (C : Cutoff) (L : ℝ) (x : space n)
    (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ (K : Set 𝓢(E m, ℂ)) (M : ℝ), IsCompact K ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, Admissible L (F h s) ∧
      ∀ t ∈ Set.Icc 0 L, ∀ p,
        (C.band.weight p = 0 ∧ F h s t p = 0) ∨
        Nonempty (Window D C L h p (s • x) K M (F h s t p))

theorem StrictWindow.integral {F : ℝ → ℝ → ℝ → ℝ → ℂ}
    (H : StrictWindow D C L x F) (hL : 0 < L) :
    Rate (((m:ℝ)+1)/2-1/2) (fun h s => average L (F h s) - contribution C L D h (s • x)) := by
  obtain ⟨K,M,hK,hF⟩ := H
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((major_continuous (m:=m)).comp continuous_fourierNormal).continuousOn
  have hb : ∀ a ∈ K, major (fourierNormal a) ≤ |B| :=
    fun a ha => ((le_abs_self _).trans (hB _ ha)).trans (le_abs_self _)
  refine ⟨L * (∫ p, |C.chi (m+1) p|) * ((2*π)^(((m:ℝ)+1)/2-1) * (|B|+M)),?_⟩
  filter_upwards [hF,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hf hh hu s hs
  change 0 < h at hh
  obtain ⟨ha,he⟩ := hf s hs
  refine (average_error (C:=C) (M:=(2*π)^(((m:ℝ)+1)/2-1) * (|B|+M) * h^(((m:ℝ)+1)/2-1/2)) hL ha ?_).trans ?_
  · intro t ht p
    rcases he t ht p with ⟨hp,hz⟩ | W
    · simp [hz,leadingDensity,hp,Cutoff.chi,stationaryTerm]
    · exact W.some.bound hh hu.le (abs_nonneg B) hb
  · exact le_of_eq (by ring)


theorem sum_contribution (B : CircuitFamily n (m+1) k) (C : Cutoff)
    (y : space n) {h : ℝ} (hh : 0 < h) :
    (∑ i, contribution C B.L (B.circuits i) h y) =
      h^(((m:ℝ)+1)/2-1) • B.geometric C h y := by
  unfold CircuitFamily.geometric
  rw [mul_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  simp only [contribution,stationaryTerm,flightShift,CircuitFamily.length,
    CircuitFamily.W,CircuitFamily.scalar,amplitude,Nat.cast_succ,
    Real.mul_rpow (show (0:ℝ) ≤ 2*π by positivity) hh.le,Complex.real_smul,Complex.ofReal_mul]
  ring

structure Propagation (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n (m+1) k)
    (C : Cutoff) (x : space n) where
  localTrace : Fin k → ℝ → ℝ → ℝ → ℝ → ℂ
  split : Rate (((m:ℝ)+1)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
    ∑ i, average B.L (localTrace i h s))
  strict : ∀ i, StrictWindow (B.circuits i) C B.L x (localTrace i)

variable {B : CircuitFamily n (m+1) k}

theorem Propagation.remainder (T : Propagation hn hR B C x) :
    Rate (((m:ℝ)+1)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
      h^(((m:ℝ)+1)/2-1) • B.geometric C h (s • x)) := by
  let F := fun (i : Fin k) (h s : ℝ) =>
    average B.L (T.localTrace i h s) - contribution C B.L (B.circuits i) h (s • x)
  have he (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) : Rate (((m:ℝ)+1)/2-1/2) (F i) :=
    (T.strict i).integral B.pos
  have hr := T.split.add ((Rate.sum univ F he).lower
    (show ((m:ℝ)+1)/2-3/4 ≤ ((m:ℝ)+1)/2-1/2 by linarith))
  obtain ⟨A,hA⟩ := hr
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha hh s hs
  change 0 < h at hh
  simpa only [F,Finset.sum_sub_distrib,sub_add_sub_cancel,sum_contribution B C _ hh] using ha s hs

theorem Propagation.approximation (H : ∀ x, Nonempty (Propagation hn hR B C x)) :
    B.Approximation C hn hR := by
  intro y
  simpa only [Nat.cast_succ,Rate] using (H y).some.remainder

def Windows (hn : 3 ≤ n) (hR : Regular n R) (C : Cutoff) {r : ℕ} [NeZero r]
    (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∀ x, Nonempty (Propagation hn hR B C x)

theorem Windows.approximation {r : ℕ} [NeZero r] {B : CircuitFamily n r k}
    (H : Windows hn hR C B) : B.Approximation C hn hR := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact Propagation.approximation H

end Polygon.Transfer.NormalForm
