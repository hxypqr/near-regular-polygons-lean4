import Polygon.CornerRateBrownianReflection

/-! A dyadic stopping-time approximation. The first crossing is detected
on a time interval by the path up to its right endpoint. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential

attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

abbrev Time := Icc (0:ℝ) 1

def reached (θ t : ℝ) (a : Time) := {γ : BridgePath | ∃ u ≤ a, t ≤ face θ (γ u)}

lemma reached_closed (θ t : ℝ) (a : Time) : IsClosed (reached θ t a) := by
  let S := {p : BridgePath × Time | p.2 ≤ a ∧ t ≤ face θ (p.1 p.2)}
  have hc : Continuous (fun p : BridgePath × Time => p.1 p.2) := by fun_prop
  have hS : IsClosed S := (isClosed_le continuous_snd continuous_const).inter
    (isClosed_le continuous_const ((face θ).continuous_of_finiteDimensional.comp hc))
  have h : reached θ t a = Prod.fst '' S := by
    ext γ
    constructor
    · rintro ⟨u,hu,hf⟩
      exact ⟨(γ,u),⟨hu,hf⟩,rfl⟩
    · rintro ⟨⟨f,u⟩,hu,rfl⟩
      exact ⟨u,hu⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ hS

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} (B : Motion L)

def cell (θ t : ℝ) (a b : Time) := B.W ⁻¹' (reached θ t b \ reached θ t a)

lemma cell_measurable (θ t : ℝ) (a b : Time) : MeasurableSet (B.cell θ t a b) :=
  B.path_measurable ((reached_closed θ t b).measurableSet.diff
    (reached_closed θ t a).measurableSet)

lemma cell_add (θ t : ℝ) {a b c : Time} (h : a ≤ b) (k : b ≤ c)
    (U : Set Ω) (hU : MeasurableSet U) :
    L.μ (B.cell θ t a c ∩ U) =
      L.μ (B.cell θ t a b ∩ U) + L.μ (B.cell θ t b c ∩ U) := by
  have hm : Monotone (reached θ t) := by
    rintro r s hrs γ ⟨u,hu,hf⟩
    exact ⟨u,hu.trans hrs,hf⟩
  rw [← measure_union _ ((B.cell_measurable θ t b c).inter hU)]
  · congr 1
    have h₁ := preimage_mono (f := B.W) (hm h)
    have h₂ := preimage_mono (f := B.W) (hm k)
    simp only [cell,preimage_sdiff]
    grind
  · simp only [cell,preimage_sdiff]
    grind

lemma cell_le (θ t : ℝ) (U V : Set Ω) (hU : MeasurableSet U)
    (hV : MeasurableSet V) {δ : ℝ} (hp : 0 < δ)
    (h : ∀ a b : Time, a ≤ b → b.val-a.val ≤ δ →
      L.μ (B.cell θ t a b ∩ U) ≤ L.μ (B.cell θ t a b ∩ V))
    (a b : Time) (hab : a ≤ b) :
    L.μ (B.cell θ t a b ∩ U) ≤ L.μ (B.cell θ t a b ∩ V) := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hp (show (1:ℝ)/2 < 1 by norm_num)
  have hlen : b.val - a.val ≤ δ * 2^n := by
    rw [div_pow,one_pow,div_lt_iff₀ (by positivity)] at hn
    linarith [b.property.2,a.property.1]
  clear hn
  induction n generalizing a b with
  | zero => exact h a b hab (by simpa using hlen)
  | succ n ih =>
    change a.val ≤ b.val at hab
    let c : Time := ⟨(a.val+b.val)/2,by constructor <;> linarith [a.property.1,b.property.2]⟩
    have hac : a ≤ c := show a.val ≤ (a.val+b.val)/2 by linarith
    have hcb : c ≤ b := show (a.val+b.val)/2 ≤ b.val by linarith
    rw [B.cell_add θ t hac hcb U hU,B.cell_add θ t hac hcb V hV]
    rw [pow_succ] at hlen
    exact add_le_add (ih a c hac (by dsimp [c]; linarith))
      (ih c b hcb (by dsimp [c]; linarith))

end Polygon.CornerRate.Motion
