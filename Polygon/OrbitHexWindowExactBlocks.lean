import Polygon.OrbitHexWindowExactPassage

/-! # Localized comparison only for physically occupied or stationary labels

A finite block groups the sheets of one word carrying one specified
physical circuit label. If the block is empty and there is no interior
passage through the mask loci, the discrepancy vanishes identically. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)} {hc : Away C}

namespace HexModels
variable (H : HexModels Y r Z σ η U)

def matching (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (i : Fin 48) :=
  if w ∈ Y.tipSlots r Z σ η S then
    (Y.stationarySheets S w (U S w)).filter (fun l => (H.tag S w l).2 = i)
  else ∅

def block (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (i : Fin 48)
    (hc : Away C) (D : Cutoff) (x : space 6) (k : ℕ) (h s : ℝ) :=
  let M := Hexagon.Physical.family (trials_pos j)
  ∑ l ∈ H.matching S w i, Y.hexImage U Z (adjusted M hc) D x S w l k h s

lemma sum_block (hv : ThreeVisits Y r Z σ η U) (A : HexSamples P r F)
    (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (F E)) (h s : ℝ) :
    ∑ i, H.block (F E) w i hc D x k h s = A.retainedValue Z σ η U hc D x E w k h s := by
  by_cases hw : w ∈ Y.tipSlots r Z σ η (F E)
  · simp only [block,matching,if_pos hw,HexSamples.retainedValue,hv.image_sum hw]
    exact Finset.sum_fiberwise _ _ _
  simp [block,matching,hw,HexSamples.retainedValue]

def BlockRates (A : HexSamples P r F) (hc : Away C) (D : Cutoff) (x : space 6) (k : ℕ) :=
  ∀ E, Isolated E → ∀ (w : Y.SlotWord (F E)) (i : Fin 48),
    (H.matching (F E) w i).Nonempty ∨ A.Passage Y E w i →
    Rate (target 3) (fun h s =>
      H.block (F E) w i hc D x k h s - A.mass Y E w i • hexDensity j C x i h s)

variable {H} {A : HexSamples P r F}

theorem BlockRates.words (hP : P.t < 1) (hv : ThreeVisits Y r Z σ η U)
    (hb : H.BlockRates A hc D x k) : A.WordRates Z σ η U hc D x k := by
  intro E he w _
  let f := fun i h s => H.block (F E) w i hc D x k h s -
    A.mass Y E w i • hexDensity j C x i h s
  have h (i : Fin 48) : Rate (target 3) (f i) := by
    by_cases hp : (H.matching (F E) w i).Nonempty ∨ A.Passage Y E w i
    · exact hb E he w i hp
    obtain ⟨hm,hn⟩ := not_or.mp hp
    have hz := Finset.not_nonempty_iff_eq_empty.mp hm
    exact ⟨0,Eventually.of_forall fun h s _ => by
      simp [f,block,hz,A.mass_zero_of_no_passage hP hn]⟩
  obtain ⟨B,hB⟩ := Rate.sum Finset.univ f (fun i _ => h i)
  refine ⟨B,?_⟩
  filter_upwards [hB] with h hh s hs
  have he' := hh s hs
  simp only [f,Finset.sum_sub_distrib] at he'
  rw [H.sum_block hv A] at he'
  exact he'

theorem BlockRates.of_densities (hP : P.t < 1)
    (hb : ∀ E, Isolated E → ∀ (w : Y.SlotWord (F E)) (i : Fin 48),
      (H.matching (F E) w i).Nonempty ∨ A.Passage Y E w i →
      ImageDensity j i C x (A.weights Y E w i) (H.block (F E) w i hc D x k)) :
    H.BlockRates A hc D x k := by
  intro E he w i hi
  exact (hb E he w i hi).rate (A.weights_continuous hP).continuousOn.integrableOn_Icc

end HexModels

/-! ## Rigidity and stability from the single-circuit estimates -/

def HexBlockComparison (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, let M := Hexagon.Physical.family (trials_pos j)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Subdivision hn hR (baseLength (trials j))),
      P.t + P.t < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ (ρ : Accuracy P) (ε : ℝ), (∀ S e X, Reference P r S e X → 0 < ρ S e X) ∧ 0 < ε ∧
      ∀ (η : ℝ) (Y : Mesh P) (Z : Slab) (σ : Accuracy P) (U : Y.Anchors)
        (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
        (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) →
        0 < η → η < ε → 4 * Y.ε ≤ r → Y.ShortPair Z η → Z.Supported →
        Confined Y.A P.radius (P.t+P.t) Z → Mesh.InBand (adjusted M hc) D η →
        RefinesMixed P r ρ σ → Y.Placed r Z σ η U → ThreeVisits Y r Z σ η U →
        ∀ H : HexModels Y r Z σ η U,
        (∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
          ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) →
        ∀ (A : HexSamples P r F) (x : space 6),
          ∃ k : ℕ, target 3 ≤ k ∧ H.BlockRates A hc D x k


theorem HexBlockComparison.words (hb : HexBlockComparison hn hR) : HexWordComparison hn hR := by
  intro j
  obtain ⟨δ,hδ,hf⟩ := hb j
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro P hP
  obtain ⟨hP,hP'⟩ := lt_min_iff.mp hP
  filter_upwards [hf P hP] with r hr
  obtain ⟨ρ,ε,hρ,hε,hg⟩ := hr
  refine ⟨ρ,ε,hρ,hε,?_⟩
  intro η Y Z σ U F C D hc hs hη hη' hy hu hz hh hband ha hU hv H hsh A x
  obtain ⟨k,hk,he⟩ := hg η Y Z σ U F C D hc hs hη hη' hy hu hz hh hband ha hU hv H hsh A x
  exact ⟨k,hk,he.words (by linarith [P.pos]) hv⟩

end Polygon.Transfer.NormalForm.Sectors

namespace Polygon
open Transfer.NormalForm.Sectors

theorem near_hexagon_of_block_comparison {R : Body} (hR : Regular 6 R)
    (H : HexBlockComparison (by decide) hR) :
    Rigidity 6 R ∧ Stability 6 R (1 / (6:ℝ)) :=
  near_hexagon_of_word_comparison hR H.words

end Polygon


