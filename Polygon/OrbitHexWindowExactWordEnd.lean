import Polygon.OrbitHexWindowExactRegistered
import Polygon.OrbitHexWindowExactWordRate

/-! # Local word comparison suffices for the full hexagon theorem

There is no coverage or multiplicity hypothesis. For each physical word
only its finite-symbol comparison with the explicit integrated basepoint
weights remains. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

def HexWordComparison (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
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
        HexModels Y r Z σ η U →
        (∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
          ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) →
        ∀ (A : HexSamples P r F) (x : space 6),
          ∃ k : ℕ, target 3 ≤ k ∧ A.WordRates Z σ η U hc D x k

theorem HexWordComparison.approximation (H : HexWordComparison hn hR) (j : Fin 12) :
    ∃ (C : Cutoff) (_ : Away C),
      (Hexagon.Physical.family (trials_pos j)).Approximation C hn hR := by
  obtain ⟨δ,hδ,hδ'⟩ := H j
  obtain ⟨P,hp,hf⟩ := hex_registered_model hn hR j (lt_min hδ (by norm_num : (0:ℝ) < 1))
  obtain ⟨hp,hp'⟩ := lt_min_iff.mp hp
  obtain ⟨r,hr,hg,ρ,ε,hρ,hε,ht⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and (hf.and (hδ' P hp))).exists
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,hs,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,hm,⟨B⟩,hsf,he⟩ := hg ρ hρ ε hε
  refine ⟨C,hc,?_⟩
  intro x
  obtain ⟨m,hm',hword⟩ := ht η Y Z σ U F C D hc hs hη hη' hy hu hz hh hb ha hU hv hm hsf B x
  obtain ⟨k,hk,hk'⟩ := hword.truncated (by linarith [P.pos]) hy hm'
  obtain ⟨A,hA⟩ := (he x k _ hk).add hk'
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h hh' (hh : 0 < h) s hs'
  have hu' := hh' s hs'
  rw [sub_add_sub_cancel,sum_contribution _ _ _ hh] at hu'
  norm_num only [target,Nat.cast_ofNat,Nat.cast_succ] at hu' ⊢
  exact hu'

theorem HexWordComparison.expansion (H : HexWordComparison hn hR) :
    Hexagon.Packet.Expansion hn hR := by
  intro j
  obtain ⟨C,hc,he⟩ := H.approximation j
  refine ⟨C,hc,fun x => ?_⟩
  obtain ⟨A,hA⟩ := he x
  refine ⟨A,?_⟩
  filter_upwards [hA] with h hh s hs
  have ht := hh s hs
  rw [principalTrace,orientations]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)/2 - 1 = 1/2 by norm_num,
    show (3:ℝ)/2 - 3/4 = 3/4 by norm_num] at ht
  exact ht

end Polygon.Transfer.NormalForm.Sectors

namespace Polygon
open Transfer.NormalForm.Sectors

theorem near_hexagon_of_word_comparison {R : Body} (hR : Regular 6 R)
    (H : HexWordComparison (by decide) hR) :
    Rigidity 6 R ∧ Stability 6 R (1 / (6:ℝ)) := by
  have he : WaveRemainders (by decide) hR :=
    ⟨fun e => by cases e; exact H.expansion,fun _ h => (h rfl).elim⟩
  have hs := (wave_inverse (by decide) hR he).2 _ (sharp_exponent (by decide))
  exact ⟨hs.unique (sharp_exponent (by decide : 5 ≤ 6)).1,by norm_num at hs; exact hs⟩

end Polygon
