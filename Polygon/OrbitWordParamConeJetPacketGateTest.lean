import Polygon.OrbitWordParamConeJetPacketPair

/-! # Physical folded single-gate tests for transported packets -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open SchwartzMap Wall OrbitMark Tail
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


namespace Moving

def EndTest (m d k : ℕ) (C h : ℝ) (y ξ o : Plane) (κ : ℝ) : Prop :=
  ∀ (a : Plane → ℂ) (M : ℝ), 0 ≤ M → PacketJets a m h d k M →
  ∀ (f : Plane → ℂ) (U : Set Plane) (L : ℝ), 0 ≤ L →
    SymbolAt (dephase o h κ f) d L U →
    (∀ u ∈ tsupport a, y+√h • u ∈ U) →
    ‖∫ p, f p * state a h y ξ p‖ ≤ C*L*M

variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n} {e : Bool}
    {V : Region} {l : Option (Fin n)} {A : ℕ → ℝ} {U : Set Plane}
    {L C : ℝ} {o : Plane} {F P : Plane → ℂ}

lemma GateMask.chart_trim {g : 𝓢(Plane,ℂ)} {D : GateMask A}
    (hh : h ∈ Ioc (0:ℝ) 1) (hr : 3*(h^reserve m*h^angleExponent m) < r)
    (hc : InChart z K i e y r l) (hs : tsupport D.filter.f ⊆ U)
    (he : ∀ v, dist v (mirror z i e v) < 4*r → D.filter.f (mirror z i e v) = D.filter.f v) :
    ∀ u ∈ tsupport (trimmed (D.apply hh y g) m h), y+√h • u ∈ foldedSupport z i e K U := by
  cases l with
  | none =>
    intro u hu
    obtain ⟨hp,hq⟩ := trim_location hh hr hu
    change ball y r ⊆ interior K.pts at hc
    exact .inl ⟨hs hq,interior_subset (hc hp)⟩
  | some j => exact trim_folded hh hr hc.2.1 hs he

theorem EndTest.gate (H : EndTest m d k C h y ξ o κ)
    (hh : h ∈ Ioc (0:ℝ) 1) (hr : 3*(h^reserve m*h^angleExponent m) < r)
    (hV : V.pts = K.pts) (hc : InChart z K i e y r l)
    {D : GateMask A} {g : 𝓢(Plane,ℂ)} (hs : tsupport D.filter.f ⊆ U)
    (he : ∀ v, dist v (mirror z i e v) < 4*r → D.filter.f (mirror z i e v) = D.filter.f v)
    (hm : 0 ≤ M) (ha : PacketJets (D.apply hh y g) m h d k M)
    (hl : 0 ≤ L) (hf : SymbolAt (dephase o h κ F) d L (foldedSupport z i e K U))
    (hp : EqOn F P (interior K.pts)) (ho : ∀ p, F (mirror z i e p) = -F p) :
    ‖∫ p in interior K.pts, P p * fold V z l (trimPacket (D.apply hh y g) m hh.1 y ξ) p‖ ≤ C*L*M := by
  have hu := GateMask.chart_trim (g:=g) (D:=D) hh hr hc hs he
  have hi := physical_integrable hh.1 _ y ξ hl hf hu
  rw [fold_pair hV hc (trimPacket_ae _ _ hh.1 y ξ)
    ((state_support_trim _ _ hh.1 y ξ).trans (closedBall_subset_ball hr)) hp ho hi]
  exact H _ M hm (ha.trim hh.1) F _ L hl hf hu

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
