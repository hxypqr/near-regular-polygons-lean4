import Polygon.OrbitHexWindowExactStrict
import Polygon.OrbitHexWindowExactInverse
import Polygon.OrbitSpatialExactShielded

/-! # Unconditional finite-symbol reduction for the twelve hexagon trials

The same subdivision, supports and apertures work for every order.
Each active summand has exactly three uniformly strict visits. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

theorem hex_truncated_trace (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12)
    {δ : ℝ} (hδ : 0 < δ) :
    let M := Hexagon.Physical.family (trials_pos j)
    ∃ P : Subdivision hn hR (baseLength (trials j)), P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ ε : ℝ, 0 < ε → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (σ : Accuracy P) (U : Y.Anchors) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
          (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) ∧
          0 < η ∧ η < ε ∧ 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧
          Confined Y.A P.radius (P.t+P.t) Z ∧ Mesh.InBand (adjusted M hc) D η ∧
          RefinesMixed P r ρ σ ∧ Y.Placed r Z σ η U ∧ ThreeVisits Y r Z σ η U ∧
          (∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
            ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) ∧
          ∀ (x : space 6) (k : ℕ) (q : ℝ), q ≤ k → Rate q (fun h s =>
            M.unscaled C hn hR h (s • x) -
              Y.truncatedTrace 3 r F Z σ η U (adjusted M hc) D x k h s) := by
  obtain ⟨P,hp,r,hr,hf⟩ := hex_leading_trace hn hR j hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨τ,hτ,ht⟩ := strict_tolerance P hr ρ hρ
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,he⟩ :=
    hf τ (fun S e X h => (hτ S e X h).1) ε hε
  have hs := hv.shielded hU ha ht hu
  refine ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,?_,hU,hv,hs,?_⟩
  · intro S e X h
    obtain ⟨hd,hle,rest⟩ := ha S e X h
    exact ⟨hd,hle.trans (hτ S e X h).2,rest⟩
  intro x k q hk
  have hc' := Mesh.trace_truncation_of_shielded (m:=3) (by decide : 5 ≤ 6)
    (fun S w hw hl _ => hs S w hw hl) H F x hk
  simpa only [sub_add_sub_cancel] using (he x q).add hc'

def HexTruncated (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, let M := Hexagon.Physical.family (trials_pos j)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Subdivision hn hR (baseLength (trials j))),
      P.t + P.t < δ → ∀ r : ℝ, 0 < r →
      ∃ (ρ : Accuracy P) (ε : ℝ), (∀ S e X, Reference P r S e X → 0 < ρ S e X) ∧ 0 < ε ∧
      ∀ (η : ℝ) (Y : Mesh P) (Z : Slab) (σ : Accuracy P) (U : Y.Anchors)
        (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
        (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) →
        0 < η → η < ε → 4 * Y.ε ≤ r → Y.ShortPair Z η → Z.Supported →
        Confined Y.A P.radius (P.t+P.t) Z → Mesh.InBand (adjusted M hc) D η →
        RefinesMixed P r ρ σ → Y.Placed r Z σ η U → ThreeVisits Y r Z σ η U →
        (∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
          ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) →
        (∀ (x : space 6) (k : ℕ) (q : ℝ), q ≤ k → Rate q (fun h s =>
          M.unscaled C hn hR h (s • x) - Y.truncatedTrace 3 r F Z σ η U (adjusted M hc) D x k h s)) →
        ∀ x, Y.TruncatedComparison M r F Z σ η U hc D x

theorem HexTruncated.approximation (H : HexTruncated hn hR) (j : Fin 12) :
    ∃ (C : Cutoff) (_ : Away C),
      (Hexagon.Physical.family (trials_pos j)).Approximation C hn hR := by
  obtain ⟨δ,hδ,hδ'⟩ := H j
  obtain ⟨P,hp,r,hr,hf⟩ := hex_truncated_trace hn hR j hδ
  obtain ⟨ρ,ε,hρ,hε,ht⟩ := hδ' P hp r hr
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,hs,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,hsf,he⟩ := hf ρ hρ ε hε
  refine ⟨C,hc,?_⟩
  intro x
  obtain ⟨k,hk,hk'⟩ := ht η Y Z σ U F C D hc hs hη hη' hy hu hz hh hb ha hU hv hsf he x
  obtain ⟨A,hA⟩ := (he x k _ hk).add hk'
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h hh' (hh : 0 < h) s hs'
  have hu' := hh' s hs'
  rw [sub_add_sub_cancel,sum_contribution _ _ _ hh] at hu'
  norm_num only [target,Nat.cast_ofNat,Nat.cast_succ] at hu' ⊢
  exact hu'

theorem HexTruncated.expansion (H : HexTruncated hn hR) :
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

theorem near_hexagon_of_truncation {R : Body} (hR : Regular 6 R)
    (H : HexTruncated (by decide) hR) :
    Rigidity 6 R ∧ Stability 6 R (1 / (6:ℝ)) := by
  have he : WaveRemainders (by decide) hR :=
    ⟨fun e => by cases e; exact H.expansion,fun _ h => (h rfl).elim⟩
  have hs := (wave_inverse (by decide) hR he).2 _ (sharp_exponent (by decide))
  exact ⟨hs.unique (sharp_exponent (by decide : 5 ≤ 6)).1,by norm_num at hs; exact hs⟩

end Polygon
