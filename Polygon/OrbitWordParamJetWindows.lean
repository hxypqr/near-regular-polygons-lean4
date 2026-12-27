import Polygon.OrbitWordParamJet
import Polygon.OrbitWordParamPhysical

/-! # Finite differentiability estimates as input to the geometric trace formula -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {C : Cutoff} {x : space n}

def jetConstant (m : ℕ) (A B : ℝ) := fourierBound m (sobolevBound m A B)

lemma jetConstant_nonneg {A B : ℝ} : 0 ≤ jetConstant m A B :=
  fourierBound_nonneg sobolevBound_nonneg

/-- Local data stated using derivatives of the amplitude after change of variables.
No Fourier transform or asymptotic formula is required in these hypotheses. -/
structure JetPatch (D : Circuit n (m+1)) (C : Cutoff) (L h p : ℝ) (y : space n)
    (M A B : ℝ) (z : ℂ) where
  T : Arms m
  elapsed : ∑ i, T i = L
  s : Arms m
  inside : ∀ i, s i ∈ Set.Ioo (0:ℝ) (lengths D (h • y) i)
  chart : Chart (lengths D (h • y)) T s p
  a : V m → ℂ
  derivatives : Jet A B (transport chart.g chart.U a)
  origin : ‖radial (lengths D (h • y)) s • a 0 - (↑(angular D):ℂ)‖ ≤ M * √h
  integral : z = C.chi (m+1) p • chart.integral a h

structure JetPartition (D : Circuit n (m+1)) (C : Cutoff) (L h p : ℝ) (y : space n)
    (M A B : ℝ) (z : ℂ) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  unity : ∑ i, weight i = 1
  value : Fin count → ℂ
  active : ∀ i, weight i ≠ 0 → Nonempty (JetPatch D C L h p y M A B (value i))
  split : z = ∑ i, weight i • value i

variable {D : Circuit n (m+1)} {L h p M A B : ℝ} {y : space n} {z : ℂ}

def JetPatch.toPatch (Y : JetPatch D C L h p y M A B z) :
    Patch D C L h p y M (jetConstant m A B) z :=
  ⟨Y.T,Y.elapsed,Y.s,Y.inside,Y.chart,Y.a,Y.derivatives.symbol,
    Y.derivatives.pull_symbol,Y.derivatives.major_le,Y.origin,Y.integral⟩

def JetPartition.toPartition (P : JetPartition D C L h p y M A B z) :
    Partition D C L h p y M (jetConstant m A B) z :=
  ⟨P.count,P.weight,P.nonneg,P.unity,P.value,
    fun i hi => (P.active i hi).map JetPatch.toPatch,P.split⟩

def JetPatched (D : Circuit n (m+1)) (C : Cutoff) (L : ℝ) (x : space n)
    (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ M A B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, Admissible L (F h t) ∧
    ∀ u ∈ Set.Icc 0 L, ∀ p,
      (C.band.weight p = 0 ∧ F h t u p = 0) ∨
      (C.band.weight p ≠ 0 ∧ Nonempty (JetPartition D C L h p (t • x) M A B (F h t u p)))

theorem JetPatched.patched {F : ℝ → ℝ → ℝ → ℝ → ℂ} (H : JetPatched D C L x F) :
    Patched D C L x F := by
  obtain ⟨M,A,B,hF⟩ := H
  refine ⟨M,jetConstant m A B,jetConstant_nonneg,?_⟩
  filter_upwards [hF] with h hh t ht
  refine ⟨(hh t ht).1,?_⟩
  intro u hu p
  exact ((hh t ht).2 u hu p).imp_right
    (fun hw => ⟨hw.1, hw.2.map JetPartition.toPartition⟩)

structure JetTrace (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n (m+1) k)
    (C : Cutoff) (x : space n) where
  localTrace : Fin k → ℝ → ℝ → ℝ → ℝ → ℂ
  split : Rate (((m:ℝ)+1)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
    ∑ i, average B.L (localTrace i h s))
  strict : ∀ i, JetPatched (B.circuits i) C B.L x (localTrace i)

def JetTrace.physical {B : CircuitFamily n (m+1) k} (T : JetTrace hn hR B C x) :
    PatchedTrace hn hR B C x :=
  ⟨T.localTrace,T.split,fun i => (T.strict i).patched⟩

def JetWindows (hn : 3 ≤ n) (hR : Regular n R) (C : Cutoff) {r : ℕ} [NeZero r]
    (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∀ x, Nonempty (JetTrace hn hR B C x)

variable {r : ℕ} [NeZero r] {F : CircuitFamily n r k}

theorem JetWindows.physical (H : JetWindows hn hR C F) : PhysicalWindows hn hR C F := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∀ x, Nonempty (JetTrace hn hR F C x) at H
    exact fun x => (H x).map JetTrace.physical

theorem JetWindows.approximation (H : JetWindows hn hR C F) (hc : Away C) :
    F.Approximation C hn hR :=
  H.physical.approximation hc

theorem JetWindows.word (H : JetWindows hn hR C F) (hc : Away C) (d : ℕ) :
    WordProof hn hR d (Wave.moment F.W F.first d) :=
  H.physical.word hc d

end Polygon.Transfer.NormalForm
