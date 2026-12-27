import Polygon.OrbitWordParamConeDynamic

/-! # An entrance to the stationary-phase windows using moving cone integrals -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n] {D : Circuit n (m+1)} {C : Cutoff} {a b K : ℝ}

/-- Such data exist from the frequency gap alone at each strictly
diffractive circuit. The moving spatial chart does not enter the choice. -/
structure Prepared (D : Circuit n (m+1)) (C : Cutoff) (a b K : ℝ) where
  gates : Gates m
  M : ℝ
  positive : 0 < a
  estimate : ∀ᶠ h in 𝓝[>] (0:ℝ), Controlled D C a b K M h gates

theorem prepare (D : Circuit n (m+1)) (hn : 5 ≤ n)
    (hc : Away C) (ha : 0 < a) (hK : 0 ≤ K) : Nonempty (Prepared D C a b K) := by
  obtain ⟨G,M,_,h⟩ := dynamic_control D (b:=b) hn ha hK hc
  exact ⟨G,M,ha,h⟩

structure MovingPatch (P : Prepared D C a b K) (L h p : ℝ) (y : space n)
    (A B : ℝ) (z : ℂ) where
  T : Arms m
  elapsed : ∑ i, T i = L
  s : Arms m
  radii : Admits a b (lengths D (h • y)) s
  chart : Chart (lengths D (h • y)) T s p
  θ : V m → Field m
  small : Near D K h (θ 0)
  taper : V m → ℂ
  plateau : taper 0 = 1
  derivatives : Jet A B (transport chart.g chart.U
    (fun x => taper x * movingSymbol D P.gates θ (lengths D (h • y)) s h p x))
  value : z = C.chi (m+1) p • movingIntegral D P.gates θ chart taper h

structure MovingPartition (P : Prepared D C a b K) (L h p : ℝ) (y : space n)
    (A B : ℝ) (z : ℂ) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  unity : ∑ i, weight i = 1
  value : Fin count → ℂ
  active : ∀ i, weight i ≠ 0 → Nonempty (MovingPatch P L h p y A B (value i))
  split : z = ∑ i, weight i • value i

variable {P : Prepared D C a b K} {L h p A B : ℝ} {y : space n} {z : ℂ}

def MovingPatch.jet (X : MovingPatch P L h p y A B z)
    (he : Controlled D C a b K P.M h P.gates) (hp : C.band.weight p ≠ 0) :
    JetPatch D C L h p y P.M A B z where
  T := X.T
  elapsed := X.elapsed
  s := X.s
  inside := X.radii.inside P.positive
  chart := X.chart
  a := fun x => X.taper x * movingSymbol D P.gates X.θ (lengths D (h • y)) X.s h p x
  derivatives := X.derivatives
  origin := by
    rw [X.plateau,one_mul]
    exact he _ X.small _ _ X.radii _ hp
  integral := X.value.trans (congrArg (C.chi (m+1) p • ·)
    (moving_integral D P.gates X.θ X.chart X.taper h))

def MovingPartition.jet (X : MovingPartition P L h p y A B z)
    (he : Controlled D C a b K P.M h P.gates) (hp : C.band.weight p ≠ 0) :
    JetPartition D C L h p y P.M A B z :=
  ⟨X.count,X.weight,X.nonneg,X.unity,X.value,
    fun i hi => (X.active i hi).map (fun Y => Y.jet he hp),X.split⟩

def MovingWindows (P : Prepared D C a b K) (L : ℝ) (x : space n)
    (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ A B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, Admissible L (F h t) ∧
    ∀ u ∈ Set.Icc 0 L, ∀ p,
      (C.band.weight p = 0 ∧ F h t u p = 0) ∨
      (C.band.weight p ≠ 0 ∧
        Nonempty (MovingPartition P L h p (t • x) A B (F h t u p)))

variable {x : space n} {F : ℝ → ℝ → ℝ → ℝ → ℂ}

theorem MovingWindows.jet (H : MovingWindows P L x F) : JetPatched D C L x F := by
  obtain ⟨A,B,hF⟩ := H
  refine ⟨P.M,A,B,?_⟩
  filter_upwards [hF,P.estimate] with h hf he t ht
  refine ⟨(hf t ht).1,fun u hu p => ?_⟩
  exact ((hf t ht).2 u hu p).imp_right
    (fun hp => ⟨hp.1,hp.2.map (fun X => X.jet he hp.1)⟩)

theorem MovingWindows.patched (H : MovingWindows P L x F) : Patched D C L x F :=
  H.jet.patched

end Cone

end Polygon.Transfer.NormalForm
