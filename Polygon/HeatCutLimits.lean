import Polygon.Chart
import Polygon.GapCut

/-! # Whole-cluster limits with a common class of normalized cut responses -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology

def CutLimits (R : Body) (Q : Body → Body) (G : (ℝ → ℝ) → Prop) : Prop :=
  ∀ K : ℕ → Body, Approaches K R →
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ → ℝ) (g : ℝ → ℝ), StrictMono φ ∧
    (∀ H t, 0 < t →
      Tendsto (fun i => (firstHeat (Q (K (φ i))) t (gapCutoff R H) -
        firstHeat (K (φ i)) t (gapCutoff R H)) / loss Q (K (φ i))) atTop (𝓝 (c H t))) ∧
    (∀ t, 0 < t → Tendsto (fun H => c H t) atTop (𝓝 (g t))) ∧
    ((∀ i, loss Q (K (φ i)) = 0) ∨ G g)

def UniformCuts (R : Body) (Q : Body → Body) : Prop :=
  ∃ (G : (ℝ → ℝ) → Prop) (L : ℝ → ℝ) (e : ℝ), CutLimits R Q G ∧
    (∀ t, 0 ≤ L t) ∧ (∀ g, G g → ∀ t, 0 < t → |g t| ≤ L t) ∧
    0 < e ∧ e < 1/2 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ g, G g →
      Four.bracket e (fun x => g (x^2*T)) ≤ -Real.exp (-0.28/T)

def AtScale (R : Body) (Q : Body → Body) (L : ℝ → ℝ) (e T : ℝ) : Prop :=
  ∀ K : ℕ → Body, Approaches K R →
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ → ℝ) (g : ℝ → ℝ), StrictMono φ ∧
    (∀ H t, 0 < t →
      Tendsto (fun i => (firstHeat (Q (K (φ i))) t (gapCutoff R H) -
        firstHeat (K (φ i)) t (gapCutoff R H)) / loss Q (K (φ i))) atTop (𝓝 (c H t))) ∧
    (∀ t, 0 < t → Tendsto (fun H => c H t) atTop (𝓝 (g t))) ∧
    (∀ t, 0 < t → |g t| ≤ L t) ∧
    ((∀ i, loss Q (K (φ i)) = 0) ∨
      Four.bracket e (fun x => g (x^2*T)) ≤ -Real.exp (-0.28/T))

theorem CutLimits.pointwise {R : Body} {Q : Body → Body} {G : (ℝ → ℝ) → Prop}
    {L : ℝ → ℝ} {e T : ℝ} (h : CutLimits R Q G) (h₀ : ∀ t, 0 ≤ L t)
    (hL : ∀ g, G g → ∀ t, 0 < t → |g t| ≤ L t)
    (hs : ∀ g, G g → Four.bracket e (fun x => g (x^2*T)) ≤ -Real.exp (-0.28/T)) :
    AtScale R Q L e T := by
  intro K hK
  obtain ⟨φ,c,g,hφ,hc,hg,hz|hG⟩ := h K hK
  · refine ⟨φ,fun _ _ => 0,fun _ => 0,hφ,?_,fun _ _ => tendsto_const_nhds,
      fun t _ => by simpa using h₀ t,Or.inl hz⟩
    intro H t _
    simp only [hz,div_zero]
    exact tendsto_const_nhds
  exact ⟨φ,c,g,hφ,hc,hg,hL _ hG,Or.inr (hs _ hG)⟩

theorem UniformCuts.scales {R : Body} {Q : Body → Body} (h : UniformCuts R Q) :
    ∃ (L : ℝ → ℝ) (e : ℝ), (∀ t, 0 ≤ L t) ∧ 0 < e ∧ e < 1/2 ∧
      ∀ᶠ T in 𝓝[>] (0:ℝ), AtScale R Q L e T := by
  obtain ⟨G,L,e,h,h₀,hL,he₀,he,hs⟩ := h
  exact ⟨L,e,h₀,he₀,he,hs.mono fun _ hT => h.pointwise h₀ hL hT⟩

end Polygon.HeatSample

