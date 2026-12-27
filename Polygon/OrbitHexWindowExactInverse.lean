import Polygon.OrbitHexWindowExactTrace
import Polygon.OrbitHexWindowExactEntry
import Polygon.OrbitSpatialMidpoint
import Polygon.ConvexOrderInverse

/-! # One remaining exact-order comparison for the near-regular hexagon

Only the three-visit physical sum and the midpoint tests occur in the
comparison. The localization theorem supplies the schedules, arbitrarily
small common tolerances and the estimate to every order for the complement. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

def HexMidpoints (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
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
        (∀ (x : space 6) (q : ℝ), Rate q (fun h s =>
          M.unscaled C hn hR h (s • x) - Y.leadingTrace 3 r F Z σ η U (adjusted M hc) D x h s)) →
        ∀ x, Y.MidpointComparison M r F Z σ η U hc D x

theorem HexMidpoints.approximation (H : HexMidpoints hn hR) (j : Fin 12) :
    ∃ (C : Cutoff) (_ : Away C),
      (Hexagon.Physical.family (trials_pos j)).Approximation C hn hR := by
  obtain ⟨δ,hδ,hδ'⟩ := H j
  obtain ⟨P,hp,r,hr,hf⟩ := hex_leading_trace hn hR j hδ
  obtain ⟨ρ,ε,hρ,hε,ht⟩ := hδ' P hp r hr
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,hs,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,he⟩ := hf ρ hρ ε hε
  refine ⟨C,hc,?_⟩
  intro x
  have hm := ht η Y Z σ U F C D hc hs hη hη' hy hu hz hh hb ha hU hv he x
  have htest := hm.rate (by decide) (family_inward (trials_pos j))
  obtain ⟨A,hA⟩ := (he x (target (2+1))).add htest
  refine ⟨A,?_⟩
  filter_upwards [hA] with h hh' s hs'
  have hu' := hh' s hs'
  norm_num only [target,Nat.cast_ofNat,Nat.cast_succ,sub_add_sub_cancel] at hu' ⊢
  exact hu'

theorem HexMidpoints.expansion (H : HexMidpoints hn hR) :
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

theorem near_hexagon_of_midpoints {R : Body} (hR : Regular 6 R)
    (H : HexMidpoints (by decide) hR) :
    Rigidity 6 R ∧ Stability 6 R (1 / (6:ℝ)) := by
  have he : WaveRemainders (by decide) hR :=
    ⟨fun e => by cases e; exact H.expansion,fun _ h => (h rfl).elim⟩
  have hs := (wave_inverse (by decide) hR he).2 _ (sharp_exponent (by decide))
  exact ⟨hs.unique (sharp_exponent (by decide : 5 ≤ 6)).1,by norm_num at hs; exact hs⟩

end Polygon
