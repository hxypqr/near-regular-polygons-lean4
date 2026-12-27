import Polygon.OrbitWordParamConeJetSymbol

/-! # The two signs of an angular pair, in arbitrary smooth spatial coordinates -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} {V : Bool → Set Rays} {P : Bool → X → Rays}

lemma symbol_sub (A B : ℕ → ℂ) (k : ℕ) (q : ℝ) :
    symbol (fun i => A i - B i) k q = symbol A k q - symbol B k q := by
  simp only [symbol,mul_sub,Finset.sum_sub_distrib]

def arrival (P : Bool → X → Rays) (x : X) :=
  (P false x).2.1 + (P false x).2.2

theorem strict_spatial_pair (H : ∀ b, StrictBand T d (V b)) (W : Slab)
    (hS : IsCompact S) (hp : ∀ b, MapsTo (P b) S (V b))
    (hs : ∀ b x, x ∈ S → ContDiffAt ℝ ∞ (P b) x)
    (hr : ∀ x ∈ S, (P true x).2 = (P false x).2) :
    ∃ (A : ℕ → X → ℂ) (R : ℕ → ℝ → X → ℂ),
      A 0 = W.initial ∘ P false - W.initial ∘ P true ∧
      (∀ i x, x ∈ S → ContDiffAt ℝ ∞ (A i) x) ∧
      (∀ k, Jet.Uniform S (R k)) ∧
      ∀ k x, x ∈ S → ∀ h p t : ℝ, p/h ≠ 0 →
        W.delayPair (fun b => P b x) h p t = phase (p/h*(arrival P x-t)) *
          (symbol (fun i => A i x) k (p/h) + (Complex.I / ((p/h : ℝ):ℂ))^(k+1) * R k (p/h) x) := by

  obtain ⟨A,F,hA,ha,hF,he⟩ := (H false).spatial_symbol W hS (hp false) (hs false)
  obtain ⟨B,G,hB,hb,hG,hg⟩ := (H true).spatial_symbol W hS (hp true) (hs true)
  refine ⟨fun i => A i - B i,fun k q => F k q - G k q,by simp only [hA,hB],
    fun i x hx => (ha i x hx).sub (hb i x hx),fun k => (hF k).sub (hG k),?_⟩
  intro k x hx h p t hq
  simp only [delayPair,he k x hx h p t hq,hg k x hx h p t hq,hr x hx,arrival,Pi.sub_apply]
  rw [symbol_sub (fun i => A i x) (fun i => B i x)]
  ring

end Polygon.Transfer.NormalForm.Cone.Slab
