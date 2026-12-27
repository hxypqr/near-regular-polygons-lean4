import Polygon.OrbitSpatialStrictTrace
import Polygon.OrbitRouteStrictMasks

/-! # Strict normal form on the entire supports of the moving cutoffs -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Axis CornerPlan
variable {m j : ℕ} [NeZero m] {h₅ : 5 ≤ N}
    {B : Shear.Selection N (canonical h₅).available (Fin m)}
    {O : Fin j → Order N m (Fin m)}


def ShieldedTerms (Y : Mesh P) (r : ℝ) (Z : Slab) (σ : Accuracy P) (η : ℝ)
    (U : Y.Anchors) (M : CircuitFamily N m j) :=
  ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, ∀ l ∈ Y.retainedSheets S w (U S w),
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ hl : l ∈ sheets e T X,
      let G := CornerPlan.plan e T X hl
      G.Located R ∧ G.ResolvedPlan R M ∧ ∀ i ∈ G.strictCuts, Y.Shielded Z S w i

theorem shielded_trace (hn : 3 ≤ N) (I : IsolatedWindow h₅ hR B O)
    (hm : 3 ≤ m) (hj : 0 < j) (hg : ∀ i, (O i).legal B.F)
    {δ : ℝ} (hδ : 0 < δ) :
    let M := Order.family O B h₅ hm hj hg
    ∃ P : Subdivision hn hR (∑ i, B.length i), P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ ε : ℝ, 0 < ε → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (σ : Accuracy P) (U : Y.Anchors) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
          (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) ∧
          0 < η ∧ η < ε ∧ 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧
          Confined Y.A P.radius (P.t+P.t) Z ∧ Mesh.InBand (adjusted M hc) D η ∧
          RefinesMixed P r ρ σ ∧ Y.Placed r Z σ η U ∧ ShieldedTerms Y r Z σ η U M ∧
          ∀ (x : space N) (q : ℝ), Rate q (fun h s =>
            bandTrace (domain hn hR x h s) (adjusted M hc) h
              (Spectral.U (domain hn hR x h s) (∑ i, B.length i)) -
              Y.mixedTrace r F Z σ η U (adjusted M hc) D x h s) := by
  obtain ⟨P,hp,r,hr,hf⟩ := strict_trace hn I hm hj hg hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨τ,hτ,ht⟩ := strict_tolerance P hr ρ hρ
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,he⟩ :=
    hf τ (fun S e X h => (hτ S e X h).1) ε hε
  refine ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,?_,hU,?_,he⟩
  · intro S e X h
    obtain ⟨ha₁,ha₂,ha₃⟩ := ha S e X h
    exact ⟨ha₁,ha₂.trans (hτ S e X h).2,ha₃⟩
  intro S w hw l hl
  obtain ⟨h,hd,hc'⟩ := hv S w hw l hl
  exact ⟨h,hd,hc',fun _ hi => hU.shielded ha ht hu hw h hi⟩

namespace Mesh
variable {Y : Mesh P} {Z : Slab} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {η : ℝ} {σ : Accuracy P} {U : Y.Anchors}
    {M : CircuitFamily N m j} {l : Fin (S.degree+1) → Beam.Image}

theorem retained_options (H : ShieldedTerms Y r Z σ η U M)
    (hw : w ∈ Y.tipSlots r Z σ η S) (hl : l ∈ Y.retainedSheets S w (U S w)) :
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ ha : l ∈ sheets e T X, let G := CornerPlan.plan e T X ha
      G.Located R ∧ (G.RadialChange ∨ (¬G.Varies R ∧
        (∀ i ∈ G.cuts, i+1 ∉ G.cuts ∧ i-1 ∉ G.cuts) ∧
        ((∃ A ⊆ G.cuts, A.card = m+1 ∧ ∀ i ∈ A, Y.Shielded Z S w i) ∨
          G.Leading R M ∧ ∀ i ∈ G.cuts, Y.Shielded Z S w i))) := by
  obtain ⟨ha,hd,hc,hb⟩ := H S w hw l hl
  refine ⟨ha,hd,?_⟩
  rcases hc with hv | ⟨hv,hs,he | he⟩
  · exact .inl hv
  · obtain ⟨A,hA,hc⟩ := Finset.exists_subset_card_eq he
    exact .inr ⟨hv,hs,.inl ⟨A,fun _ hi => ((mem_strictCuts _).mp (hA hi)).1,hc,
      fun _ hi => hb _ (hA hi)⟩⟩
  exact .inr ⟨hv,hs,.inr ⟨he,fun i hi => hb i
    ((mem_strictCuts i).mpr ⟨hi,(he.1 i hi).2.2⟩)⟩⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
