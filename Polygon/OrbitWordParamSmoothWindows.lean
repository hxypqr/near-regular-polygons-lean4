import Polygon.OrbitWordParamSmoothCharts
import Polygon.OrbitWordParamJetWindows

/-! # Smooth physical windows with no quantitative Fourier hypotheses -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {C : Cutoff} {x : space n}

/-- An actual local cyclic integral. The inverse and amplitude belong to a
single jointly smooth family, with parameters in a compact set. -/
structure SmoothPatch (D : Circuit n (m+1)) (C : Cutoff) (L h p : ℝ) (y : space n)
    (M : ℝ) (S : SmoothCharts m) (z : ℂ) where
  T : Arms m
  elapsed : ∑ i, T i = L
  s : Arms m
  inside : ∀ i, s i ∈ Set.Ioo (0:ℝ) (lengths D (h • y) i)
  chart : Chart (lengths D (h • y)) T s p
  param : S.X
  admissible : param ∈ S.P
  inverse : chart.g = S.g param
  domain : chart.U = S.U param
  origin : ‖radial (lengths D (h • y)) s • S.a param 0 - (↑(angular D):ℂ)‖ ≤ M * √h
  integral : z = C.chi (m+1) p • chart.integral (S.a param) h

def SmoothPatched (D : Circuit n (m+1)) (C : Cutoff) (L : ℝ) (x : space n)
    (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ (M : ℝ) (S : SmoothCharts m), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
    Admissible L (F h t) ∧ ∀ u ∈ Set.Icc 0 L, ∀ p,
      (C.band.weight p = 0 ∧ F h t u p = 0) ∨
      (C.band.weight p ≠ 0 ∧ ∃ (q : ℕ) (w : Fin q → ℝ) (v : Fin q → ℂ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∀ i, w i ≠ 0 → Nonempty (SmoothPatch D C L h p (t • x) M S (v i))) ∧
          F h t u p = ∑ i, w i • v i)

theorem SmoothPatched.jets {D : Circuit n (m+1)} {L : ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℂ}
    (H : SmoothPatched D C L x F) : JetPatched D C L x F := by
  obtain ⟨M,S,hF⟩ := H
  obtain ⟨A,B,hB⟩ := S.jets
  refine ⟨M,A,B,?_⟩
  filter_upwards [hF] with h hh t ht
  refine ⟨(hh t ht).1,?_⟩
  intro u hu p
  rcases (hh t ht).2 u hu p with hz | ⟨hp,q,w,v,hw,ho,hy,he⟩
  · exact Or.inl hz
  refine Or.inr ⟨hp,⟨q,w,hw,ho,v,?_,he⟩⟩
  intro i hi
  obtain ⟨Y⟩ := hy i hi
  refine ⟨Y.T,Y.elapsed,Y.s,Y.inside,Y.chart,S.a Y.param,?_,Y.origin,Y.integral⟩
  rw [Y.inverse,Y.domain]
  exact hB Y.param Y.admissible

structure SmoothTrace (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n (m+1) k)
    (C : Cutoff) (x : space n) where
  localTrace : Fin k → ℝ → ℝ → ℝ → ℝ → ℂ
  split : Rate (((m:ℝ)+1)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
    ∑ i, average B.L (localTrace i h s))
  strict : ∀ i, SmoothPatched (B.circuits i) C B.L x (localTrace i)

def SmoothTrace.jets {B : CircuitFamily n (m+1) k} (T : SmoothTrace hn hR B C x) :
    JetTrace hn hR B C x :=
  ⟨T.localTrace,T.split,fun i => (T.strict i).jets⟩

def SmoothWindows (hn : 3 ≤ n) (hR : Regular n R) (C : Cutoff) {r : ℕ} [NeZero r]
    (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∀ x, Nonempty (SmoothTrace hn hR B C x)

variable {r : ℕ} [NeZero r] {F : CircuitFamily n r k}

theorem SmoothWindows.jets (H : SmoothWindows hn hR C F) : JetWindows hn hR C F := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∀ x, Nonempty (SmoothTrace hn hR F C x) at H
    exact fun x => (H x).map SmoothTrace.jets

theorem SmoothWindows.physical (H : SmoothWindows hn hR C F) :
    PhysicalWindows hn hR C F := H.jets.physical

theorem SmoothWindows.approximation (H : SmoothWindows hn hR C F) (hc : Away C) :
    F.Approximation C hn hR :=
  H.physical.approximation hc

theorem SmoothWindows.word (H : SmoothWindows hn hR C F) (hc : Away C) (d : ℕ) :
    WordProof hn hR d (Wave.moment F.W F.first d) :=
  H.physical.word hc d

end Polygon.Transfer.NormalForm
