import Polygon.OrbitWordParamConeRadialMoving

/-! # A cone followed by a signed planar reflection, and the reverse order -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

variable {j : Fin N} {ε δ : ℝ}

namespace Beam
open Shear Shear.Billiard Angular Cone.Slab

variable {A B : Beam N} {u : Image}

lemma pull_sign (a : Image) (f : ℝ → ℂ) :
    ‖∫ t in (0:ℝ)..1, sign a * f t‖ = ‖∫ t in (0:ℝ)..1, f t‖ := by
  have he : ‖sign a‖ = 1 := by unfold sign; split <;> simp
  rw [intervalIntegral.integral_const_mul,norm_mul,he,one_mul]

theorem corner_before (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    (ha : A.start ≠ tip (A.edge+1)) (hy : A.stop ≠ tip (A.edge+1))
    (hb : A.stop ≠ Reflection.rightImage (B.label u) 0 B.stop)
    (ht : cornerTime 0 A.edge A.start A.stop = A.time)
    (hv : 0 < deriv (fun t : ℝ =>
      broken (tip (A.edge+1)) (Reflection.rightImage (B.label u) 0 B.stop)
        (A.stop+t • unitDir (A.stop-tip (A.edge+1)))) 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ d ε δ : ℝ, d ≤ e → ε ≤ e → ∀ hδ : 0 < δ, δ ≤ e →
    ∀ W V : Slab, A.time-d < W.lo → W.hi < A.time+d →
    ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      TickDecay hn hR A.edge A.start A.stop B.stop d ε hδ f
        (fun z h a b p => A.actual W z a b h p A.time)
        (fun z h a b p => sign u * B.pulse u V z a b h p B.time) := by
  let l := (imageWord B.edge u.1 u.2).reverse
  obtain ⟨e,he,hf⟩ := moving_flat h₅ A.edge l (a:=A.start) (y:=A.stop) (b:=B.stop)
    ha hy hb hv
  rw [ht] at hf
  refine ⟨e,he,fun d ε δ hd hε hδ hv W V hl hu f hs hk k => ?_⟩
  obtain ⟨M,hM,hm⟩ := hf d ε δ hd hε hδ hv W V hl hu f hs hk k
  refine ⟨M,hM,?_⟩
  intro h hh z hz G x hx hx' y hy hy' w hw hw' p hp q hq
  obtain ⟨hgap,hresp⟩ := hm h hh z hz x hx y hy w hw p hp q hq
  obtain ⟨ξ,hξ,α,hα,β,hβ,hr⟩ := A.radial_parameters G hgap hx' hy'
  have ht := hresp _ hξ _ hα _ hβ A.time B.time
  rw [←pull_sign u] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Radial.along]
  rw [(hr W δ h p A.time).2 t]
  have hdist (v : Plane) : B.pulse u V z v w h q B.time =
      V.planar (dist (v) (Path.iso z l w)) h q B.time := by
    unfold pulse trail
    rw [dist_comm]
  rw [hdist]
  ring

theorem corner_after (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    (ha : B.stop ≠ tip (B.edge+1)) (hy : A.stop ≠ tip (B.edge+1))
    (hb : A.stop ≠ Reflection.leftImage (A.label u) 0 A.start)
    (ht : cornerTime 0 B.edge A.stop B.stop = B.time)
    (hv : 0 < deriv (fun t : ℝ =>
      broken (Reflection.leftImage (A.label u) 0 A.start) (tip (B.edge+1))
        (A.stop+t • unitDir (A.stop-tip (B.edge+1)))) 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ d ε δ : ℝ, d ≤ e → ε ≤ e → ∀ hδ : 0 < δ, δ ≤ e →
    ∀ W V : Slab, B.time-d < V.lo → V.hi < B.time+d →
    ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      TickDecay hn hR B.edge A.start A.stop B.stop d ε hδ f
        (fun z h a b p => sign u * A.pulse u W z a b h p A.time)
        (fun z h a b p => B.actual V z a b h p B.time) := by
  let l := imageWord A.edge u.1 u.2
  have hed (x y : Plane) : broken x y = broken y x := by
    funext v
    simp only [broken]
    ring
  rw [hed (Reflection.leftImage (A.label u) 0 A.start)] at hv
  obtain ⟨e,he,hf⟩ := moving_flat h₅ B.edge l (a:=B.stop) (y:=A.stop) (b:=A.start)
    ha hy hb hv
  have ht' : cornerTime 0 B.edge B.stop A.stop = B.time :=
    (add_comm _ _).trans ht
  rw [ht'] at hf
  refine ⟨e,he,fun d ε δ hd hε hδ hv W V hl hu f hs hk k => ?_⟩
  obtain ⟨M,hM,hm⟩ := hf d ε δ hd hε hδ hv V W hl hu f hs hk k
  refine ⟨M,hM,?_⟩
  intro h hh z hz G x hx hx' y hy hy' w hw hw' p hp q hq
  obtain ⟨hgap,hresp⟩ := hm h hh z hz w hw y hy x hx q hq p hp
  obtain ⟨ξ,hξ,α,hα,β,hβ,hr⟩ := B.radial_parameters G hgap hy' hw'
  have ht := hresp _ hξ _ hα _ hβ B.time A.time
  rw [←pull_sign u] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Radial.along]
  rw [(hr V δ h q B.time).1 t]
  have hdist (v : Plane) : A.pulse u W z x v h p A.time =
      W.planar (dist v (Path.iso z l x)) h p A.time := by
    exact congrArg (fun r => W.planar r h p A.time)
      (Reflection.trail_left (A.label u) z x v)
  rw [hdist]
  ring

end Beam
end Polygon.Transfer.NormalForm.Sectors
