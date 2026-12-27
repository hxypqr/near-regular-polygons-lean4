import Polygon.OrbitWordParamConeJetDirect

/-! # Exact spatial symbol of the genuine retarded response, including direct images -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} {Q : X → Rays}

theorem StrictBand.spatial_lagged (H : StrictBand T d U) (hw : T-d < W.lo)
    (hS : IsCompact S) (hp : MapsTo Q S U) (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ Q x) :
    ∃ (A : ℕ → X → ℂ) (R : ℕ → ℝ → X → ℂ), A 0 = W.initial ∘ Q ∧
      (∀ i x, x ∈ S → ContDiffAt ℝ ∞ (A i) x) ∧
      (∀ k, Jet.Uniform S (R k)) ∧
      ∀ k x, x ∈ S → ∀ h p t : ℝ, p/h ≠ 0 →
        W.lagged (Q x) h p t = phase (p/h*((Q x).2.1+(Q x).2.2-t)) *
          (symbol (fun i => A i x) k (p/h) + (Complex.I / ((p/h : ℝ):ℂ))^(k+1) * R k (p/h) x) := by

  obtain ⟨A,F,hA,hf,hF,he⟩ := H.spatial_symbol W hS hp hs
  obtain ⟨G,hG,hg⟩ := H.spatial_direct hw hS hp hs
  refine ⟨A,fun k q => G k q + F k q,hA,hf,fun k => (hG k).add (hF k),?_⟩
  intro k x hx h p t hq
  obtain ⟨hl,hr,hs'⟩ := H.valid _ (hp hx)
  have h₀ : W.lagged (Q x) h p t = W.reflected (Q x) h p t + W.delay (Q x) h p t :=
    (W.test h p t).action_retarded hl.positive hr hs' _
  simp only [h₀,he k x hx h p t hq,hg k x hx h p t hq,Pi.add_apply]
  ring

variable {V : Bool → Set Rays} {P : Bool → X → Rays}

theorem strict_retarded_pair (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    (hS : IsCompact S) (hp : ∀ b, MapsTo (P b) S (V b))
    (hs : ∀ b x, x ∈ S → ContDiffAt ℝ ∞ (P b) x)
    (hr : ∀ x ∈ S, (P true x).2 = (P false x).2) :
    ∃ (A : ℕ → X → ℂ) (R : ℕ → ℝ → X → ℂ),
      A 0 = W.initial ∘ P false - W.initial ∘ P true ∧
      (∀ i x, x ∈ S → ContDiffAt ℝ ∞ (A i) x) ∧
      (∀ k, Jet.Uniform S (R k)) ∧
      ∀ k x, x ∈ S → ∀ h p t : ℝ, p/h ≠ 0 →
        W.lagged (P false x) h p t - W.lagged (P true x) h p t = phase (p/h*(arrival P x-t)) *
          (symbol (fun i => A i x) k (p/h) + (Complex.I / ((p/h : ℝ):ℂ))^(k+1) * R k (p/h) x) := by

  obtain ⟨A,F,hA,ha,hF,he⟩ := (H false).spatial_lagged hw hS (hp false) (hs false)
  obtain ⟨B,G,hB,hb,hG,hg⟩ := (H true).spatial_lagged hw hS (hp true) (hs true)
  refine ⟨fun i => A i - B i,fun k q => F k q - G k q,by simp only [hA,hB],
    fun i x hx => (ha i x hx).sub (hb i x hx),fun k => (hF k).sub (hG k),?_⟩
  intro k x hx h p t hq
  simp only [he k x hx h p t hq,hg k x hx h p t hq,hr x hx,arrival,Pi.sub_apply]
  rw [symbol_sub (fun i => A i x) (fun i => B i x)]
  ring

end Polygon.Transfer.NormalForm.Cone.Slab
