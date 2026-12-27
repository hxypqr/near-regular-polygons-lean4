import Polygon.OrbitWordParamUniform

/-! # Finite partitions of actual moving windows with radial amplitude bounds -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n k : ℕ} [NeZero n]
open scoped SchwartzMap

/-- The amplitude at the physical cut, before applying any normal Jacobian.
The control on its transported Fourier symbol needs only two seminorms. -/
structure Patch (D : Circuit n (m+1)) (C : Cutoff) (L h p : ℝ) (y : space n)
    (M B : ℝ) (z : ℂ) where
  T : Arms m
  elapsed : ∑ i, T i = L
  s : Arms m
  inside : ∀ i, s i ∈ Set.Ioo (0:ℝ) (lengths D (h • y) i)
  chart : Chart (lengths D (h • y)) T s p
  a : V m → ℂ
  A : 𝓢(E m, ℂ)
  change : pull A = transport chart.g chart.U a
  uniform : major (fourierNormal A) ≤ B
  origin : ‖radial (lengths D (h • y)) s • a 0 - (↑(angular D):ℂ)‖ ≤ M * √h
  integral : z = C.chi (m+1) p • chart.integral a h

/-- Partitions may vary with all parameters. Only the total trace density
needs to be measurable in the two free variables. -/
structure Partition (D : Circuit n (m+1)) (C : Cutoff) (L h p : ℝ) (y : space n)
    (M B : ℝ) (z : ℂ) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  unity : ∑ i, weight i = 1
  value : Fin count → ℂ
  active : ∀ i, weight i ≠ 0 → Nonempty (Patch D C L h p y M B (value i))
  split : z = ∑ i, weight i • value i

variable {D : Circuit n (m+1)} {C : Cutoff} {L h p M B : ℝ} {y : space n} {z : ℂ}

theorem Partition.bound (P : Partition D C L h p y M B z) (w : ℂ) (b : ℝ)
    (hb : ∀ v, Patch D C L h p y M B v → ‖v - w‖ ≤ b) : ‖z - w‖ ≤ b := by
  have he : z - w = ∑ i, P.weight i • (P.value i - w) := by
    simp only [smul_sub,sum_sub_distrib,← Finset.sum_smul,P.unity,one_smul,P.split]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun i => P.weight i * b) ?_).trans ?_)
  · intro i _
    by_cases hi : P.weight i = 0
    · simp [hi]
    rw [norm_smul,Real.norm_of_nonneg (P.nonneg i)]
    exact mul_le_mul_of_nonneg_left (hb _ (P.active i hi).some) (P.nonneg i)
  · rw [← sum_mul,P.unity,one_mul]

def Patched (D : Circuit n (m+1)) (C : Cutoff) (L : ℝ) (x : space n)
    (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ (M B : ℝ), 0 ≤ B ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, Admissible L (F h s) ∧
      ∀ t ∈ Set.Icc 0 L, ∀ p,
        (C.band.weight p = 0 ∧ F h s t p = 0) ∨
        (C.band.weight p ≠ 0 ∧ Nonempty (Partition D C L h p (s • x) M B (F h s t p)))

theorem Patched.integral {x : space n} {F : ℝ → ℝ → ℝ → ℝ → ℂ}
    (H : Patched D C L x F) (hn : 3 ≤ n) (hc : Away C) (hL : 0 < L) :
    Rate (((m:ℝ)+1)/2-1/2) (fun h s => average L (F h s) - contribution C L D h (s • x)) := by
  obtain ⟨M,B,hB,hF⟩ := H
  obtain ⟨b,hb⟩ := radial_error hn D hc x M
  refine ⟨L * (∫ p, |C.chi (m+1) p|) * ((2*π)^(((m:ℝ)+1)/2-1) * (B+b)),?_⟩
  filter_upwards [hF,hb,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hf he hh hu s hs
  change 0 < h at hh
  obtain ⟨ha,ht⟩ := hf s hs
  refine (average_error (C:=C) (M:=(2*π)^(((m:ℝ)+1)/2-1) * (B+b) *
    h^(((m:ℝ)+1)/2-1/2)) hL ha ?_).trans ?_
  · intro t ht' p
    rcases ht t ht' p with ⟨hp,hz⟩ | ⟨hp,⟨P⟩⟩
    · simp [hz,leadingDensity,hp,Cutoff.chi,stationaryTerm]
    refine P.bound _ _ ?_
    intro z W
    have ho := he s hs p hp W.T W.s W.inside W.chart W.a W.origin
    let K := {A : 𝓢(E m, ℂ) | major (fourierNormal A) ≤ B}
    let Y : Window D C L h p (s • x) K b z :=
      ⟨W.T,W.elapsed,W.s,W.chart,W.a,W.A,W.change,W.uniform,ho,W.integral⟩
    exact Y.bound hh hu.le hB (fun _ ha => ha)
  · exact le_of_eq (by ring)

end Polygon.Transfer.NormalForm
