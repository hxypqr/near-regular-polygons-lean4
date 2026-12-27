import Polygon.BridgeRadial
import Polygon.BridgeSurvival

/-! From a reflected joint bridge to the four-time comparison. -/
noncomputable section
namespace Polygon.Hinge.Tent
open MeasureTheory Filter Topology Set Real Chord
open scoped RealInnerProductSpace

variable {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure Ω} {n : ℕ} [NeZero n] {R : Body}

structure Joint (D : Excursion μ (slope n) E) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  W : Ω → Time → V
  norm : ∀ ω t, ‖W ω t‖^2 = (D.b ω t)^2 + ‖D.Z ω t‖^2
  M : V → Ω → ℝ
  maximum : ∀ u ω t, ⟪u,W ω t⟫ ≤ M u ω
  law : ∀ u : V, ‖u‖ = 1 → ∀ s : ℝ, 0 < s →
      μ.real {ω | s ≤ M u ω} = exp (-2*s^2)
  v : E
  unit : ‖v‖ = 1
  endpoint : ℝ → Ω → E
  onSphere : ∀ ε ω, ‖endpoint ε ω‖ = 1
  meas : ∀ ε, @Measurable Ω (E × C(Time,E)) _ (borel _)
    (fun ω => (endpoint ε ω,D.Z ω))
  T : Ω → Ω
  preserves : MeasurePreserving T μ μ
  flip : ∀ ω, D.b (T ω) = -D.b ω
  fixed : ∀ ω, D.Z (T ω) = D.Z ω
  even : ∀ ε ω, endpoint ε (T ω) = endpoint ε ω

namespace Joint
variable {D : Excursion μ (slope n) E} (P : Joint D V)

def Y (ε : ℝ) (ω : Ω) := radial P.v (P.endpoint ε ω) ε (D.Z ω)

omit [FiniteDimensional ℝ V] [NeZero n] in
lemma meas_Y (ε : ℝ) : Measurable (P.Y ε) := by
  letI : MeasurableSpace (E × C(Time,E)) := borel _
  letI : BorelSpace (E × C(Time,E)) := ⟨rfl⟩
  exact (continuous_radial P.v ε).measurable.comp (P.meas ε)

def survival (t s ε : ℝ) :=
  μ.real {ω | (D.b ω,P.Y ε ω) ∈ survivalSet n (√(2*t)) s}

variable [IsProbabilityMeasure μ]

theorem bridge (hn : 3 ≤ n) (hR : Regular n R)
    {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hq : Weight q)
    {b₀ b₁ ν η : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hν : 1 < ν) (hη : 0 < η)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Corner J b₀ b₁ ν η t ∧
      ContinuousOn (fun s => q s * J t s) (Icc 0 (1/2)) ∧
      ∀ s : ℝ, 0 < s → s < 1 →
        Tendsto (P.survival t s) (𝓝[>] (0:ℝ)) (𝓝 (q s * J t s))) :
    Bridge μ D.X q J := by
  refine D.bridge hq (slope_bound hn) P.W P.norm P.M P.maximum P.law hb₀ hb₁ hν hη ?_
  filter_upwards [self_mem_nhdsWithin,h] with t (ht : 0 < t) hh
  refine ⟨hh.1,hh.2.1,fun s hs hs' => ⟨experiment D hn hR hs hs' (by positivity)
    P.Y P.meas_Y (by intro ε he ω t; simp [Y,radial]) (fun ε he ω =>
      radial_dist P.v _ P.unit (P.onSphere ε ω) ε he.le _) P.T P.preserves P.flip ?_
      (hh.2.2 s hs hs')⟩⟩
  intro ε ω
  rw [Y,Y,P.even,P.fixed]

end Joint
end Polygon.Hinge.Tent
