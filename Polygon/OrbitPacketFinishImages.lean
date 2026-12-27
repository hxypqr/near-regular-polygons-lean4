import Polygon.OrbitPacketFinishAction

/-! # A sufficient test on the terminal vectors alone

For the incoming side the gate is the final smooth spatial mask.
For the outgoing side the requested angular window must be included
in the approximation. Neither test contains a propagator. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open Coherent Coherent.Moving CutOrder Wall Shear.Billiard Shear.Billiard.Angular
open ContinuousLinearMap Evolution Transfer.Ray
open scoped SchwartzMap ComplexConjugate
variable {b a : ℝ} {U : Set 𝓢(Plane,ℂ)}

variable {m : ℕ} {A : Finset (Fin (S.degree+1))}

def GateImages (F : Mobile Y Z) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4) (X : space N) (b a q : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ i : Fin (m+4),
  ∀ U : Set 𝓢(Plane,ℂ), Bornology.IsVonNBounded ℂ U →
  ∀ M : ℝ, 0 ≤ M → ∃ (V : Set 𝓢(Plane,ℂ)) (L : ℝ), Bornology.IsVonNBounded ℂ V ∧ 0 ≤ L ∧
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ s ∈ Icc (0:ℝ) 1,
    let z := h • s • X
    let K := body hn hR z
    let j := atSlot ha i
    let k := atSlot ha (i+1)
    let W := Y.screensAt S w ha z h
    let γ := h^angleExponent (m+3)
    let t := passage ha (elapsed P S) i
    ∀ hF : F.Ready z,
    let D := (F.place z hF).gates S w
    ∀ x ξ : Plane, b/2 < ‖ξ‖ → ‖ξ‖ ≤ 2*a →
      let out := PassageOutput z K hh U ρ γ t (M*h^q) x ξ
      let before := PassageOutput z K hh V ρ γ t (L*h^q) x ξ
      (∀ u : Ambient, (∃ v, u = adjoint (D (previous k)).multiplier v) →
        out (mirrorWave u) → ∃ v, before v ∧
          ‖u - adjoint (D (previous k)).multiplier (mirrorWave v)‖ ≤ L*h^q) ∧
      (∀ u : Ambient, (∃ v, u = (D j).multiplier v) →
        out u → ∃ v, before v ∧ ‖(W i).multiplier u - (D j).multiplier v‖ ≤ L*h^q)

private lemma action_error {E B R h q : ℝ} {u v : Ambient} {T : Operators Ambient}
    (hu : ‖u - v‖ ≤ R*h^q) (ht : ‖T‖ ≤ B) (hv : ‖T v‖ ≤ E*h^q) :
    ‖T u‖ ≤ B*R*h^q + E*h^q := by
  have hx := (T.le_opNorm (u-v)).trans (mul_le_mul ht hu (norm_nonneg _)
    ((norm_nonneg _).trans ht))
  rw [map_sub,←mul_assoc] at hx
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hx hv)

set_option maxHeartbeats 900000 in
theorem GateImages.folded {F : Mobile Y Z} {ha : A.card = m+4} {X : space N} {q : ℝ}
    (H : GateImages F S w ha X b a q) (h₅ : 5 ≤ N) (hs : ∀ j ∈ A, Y.Shielded Z S w j)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a) :
    FoldedTests F S w ha hc hd X b a q := by
  intro ρ hρ i U hU M hM
  obtain ⟨V,G,hV,hG,hg⟩ := H ρ hρ i U hU M hM
  obtain ⟨E,hE,he⟩ := (hs _ (CutOrder.marked ha i)).passage_actions
    h₅ F hz hc hd hb ha' ht X (m+3) q hρ hG hV
  obtain ⟨E',hE',he'⟩ := (hs _ (CutOrder.marked ha (i+1))).passage_actions
    h₅ F hz hc hd hb ha' ht X (m+3) q hρ hG hV
  obtain ⟨B,hB,hstep⟩ := Y.steps_cap Z hc hd
  refine ⟨B*G+(E+E'),by positivity,?_⟩
  filter_upwards [hg,he,he'] with h hg₀ he₀ he₁ hh s hss z hF
  let Y' := F.place z hF
  let K := body hn hR z
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  let T := Y'.passes Z hc hd K h S
  let D := Y'.gates S w
  let W := Y'.screensAt S w ha z h
  intro x ξ hlo hhi
  obtain ⟨h₁,h₂⟩ := hg₀ hh s hss hF x ξ hlo hhi
  constructor
  · intro u hu hout
    obtain ⟨v,hv,hdiff⟩ := h₁ u hu hout
    have he₀' := (he₁ hh s hss hF (passage ha (elapsed P S) i) x ξ v hlo hhi hv).2
    rw [return_mul] at he₀'
    have hcap : ‖adjoint (CutOrder.front D T k)‖ ≤ B := by
      rw [adjoint.norm_map]
      exact Sectors.Angular.clip_right (D k).multiplier_bound (hstep (S.label k) K h)
    rw [add_mul]
    change ‖adjoint (CutOrder.front D T k) u‖ ≤ _
    change ‖adjoint (CutOrder.front D T k) (adjoint (D (previous k)).multiplier
      (mirrorWave v))‖ ≤ E'*h^q at he₀'
    exact action_error (E:=E+E') (q:=q) (T:=adjoint (CutOrder.front D T k)) hdiff hcap (he₀'.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE) (by positivity)))
  intro u hu hout
  obtain ⟨v,hv,hdiff⟩ := h₂ u hu hout
  have he₀' := (he₀ hh s hss hF (passage ha (elapsed P S) i) x ξ v hlo hhi hv).1
  have hcap : ‖Y'.barriers S w (previous j) * T j‖ ≤ B :=
    Sectors.Angular.clip_left (Y'.A.supportMask_norm _) (hstep (S.label j) K h)
  rw [add_mul]
  change ‖(Y'.barriers S w (previous j) * T j) ((W i).multiplier u)‖ ≤ _
  change ‖(Y'.barriers S w (previous j) * T j) ((D j).multiplier v)‖ ≤ E*h^q at he₀'
  exact action_error (E:=E+E') (q:=q) (T:=Y'.barriers S w (previous j) * T j) hdiff hcap (he₀'.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE') (by positivity)))

end Polygon.Transfer.NormalForm.Sectors.Mesh
