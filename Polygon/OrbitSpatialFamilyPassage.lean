import Polygon.OrbitSpatialFamilyRetained
import Polygon.OrbitSpatialFamilyAdjoint
import Polygon.OrbitSpatialFamilyItinerary

/-! # Forward and adjoint packets between consecutive marked visits

The two products on the same ray run through the intervening list in
opposite orders. Both end at the same physical point, with the same
angular separation. Their envelopes are allowed to differ. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap


open CutOrder
variable {k : ℕ} [NeZero k] {A : Finset (Fin (S.degree+1))}

set_option maxHeartbeats 2200000 in
theorem passage_packets (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (ha : A.card = k) (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin k)
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := passage ha (elapsed P S) i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∃ hF : F.Ready z,
      ∀ (x ξ : Plane), Coherent.Retained z K r (h^angleExponent m) T σ B x ξ →
      let γ := h^angleExponent m
      let ρ := min (r/2) 1 * γ / 64
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ l : List (Fin N), l.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ (r/2)*γ/32 →
        ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*γ/32 <
          ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z l (point j z)) η) z'‖) ∧
      ∀ a : (F.place z hF).SlotWord S,
      let mask := (F.place z hF).gates S a
      let P₀ := (F.place z hF).passes Z hc hd K h S
      let u := view K z c j (Coherent.Moving.packet g hh x ξ)
      let out := fun (β : ℂ) (f : 𝓢(Plane,ℂ)) =>
        β • fold (room K) z l (Coherent.Moving.packet f hh y (‖ξ‖ • e))
      (∃ β : ℂ, ‖β‖ = 1 ∧ ∃ f ∈ U,
        ‖(CutOrder.follow ha (back mask P₀) i).prod u - out β f‖ ≤ M*h^q) ∧
      (∃ β : ℂ, ‖β‖ = 1 ∧ ∃ f ∈ U,
        ‖ContinuousLinearMap.adjoint (CutOrder.follow ha (CutOrder.front mask P₀) i).prod
          (mirrorWave u) - mirrorWave (out β f)‖ ≤ M*h^q) := by
  intro T
  let I := itinerary ha i
  have hi : I ≠ [] := itinerary_ne ha hs i
  have hi' : I.reverse ≠ [] := by simpa using hi
  have ht : courseTime P S I = T := itinerary_time ha i
  have ht' : courseTime P S I.reverse = T := by
    rw [← ht,courseTime,List.map_reverse,List.sum_reverse]
    rfl
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ :=
    course_family_ray F.G hz hc hd I hi (half_pos hr) (half_pos hσ) (2*B) hV m q
  obtain ⟨U',M',hU',hM',d',hd'',hm'⟩ :=
    course_family_ray F.G hz hc hd I.reverse hi' (half_pos hr) (half_pos hσ) (2*B) hV m q
  rw [ht] at hm
  rw [ht'] at hm'
  have hN : ∀ᶠ z in 𝓝 (0:space N), z ∈ Metric.closedBall (0:space N) (min d d') :=
    Metric.closedBall_mem_nhds _ (lt_min hd' hd'')
  refine ⟨U ∪ U',M+M',hU.union hU',add_nonneg hM hM',?_⟩
  filter_upwards [hm,hm',along_arc X (near_tables h₅ hR),along_arc X F.ready,
    along_arc X hN] with h he he' hk hF hv hh g hg τ hτ z K
  refine ⟨hF τ hτ,?_⟩
  intro x ξ hret γ ρ
  have hK : Arena z K := (hk τ hτ).toArena
  obtain ⟨h₁,h₂,htr⟩ := hret
  obtain ⟨c,w,p,v,y,e,j,l,hL,hw,hj,hl,hu,hg'⟩ := Coherent.Moving.retained hK htr
  refine ⟨c,w,p,v,y,e,j,l,hL,hw,hj,hl,hg',?_⟩
  intro a mask P₀ u out
  have hp : 0 ≤ h^q := by positivity
  constructor
  · obtain ⟨β,hβ,f,hf,hE⟩ := he' hh g hg x ξ ⟨h₁.le,h₂⟩ K z
      (Metric.closedBall_subset_closedBall (min_le_right _ _) (hv τ hτ)) hK
      c w p v y e j l hL hw hj hl hu (fun j => a (previous j))
    refine ⟨β,hβ,f,Or.inr hf,?_⟩
    unfold I at hE
    rw [course_back F.G Z hc hd K z h a ha i] at hE
    exact hE.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) hp)
  obtain ⟨β,hβ,f,hf,hE⟩ := he hh g hg x ξ ⟨h₁.le,h₂⟩ K z
    (Metric.closedBall_subset_closedBall (min_le_left _ _) (hv τ hτ)) hK
    c w p v y e j l hL hw hj hl hu a
  refine ⟨β,hβ,f,Or.inl hf,?_⟩
  change ‖ContinuousLinearMap.adjoint (CutOrder.follow ha
    (CutOrder.front (fun j => F.G.m z (a j)) (Y.passes Z hc hd K h S)) i).prod
    (mirrorWave u) - mirrorWave (out β f)‖ ≤ _
  rw [← itinerary_follow,adjoint_front,course_mirror,← mirror_sub,mirror_norm]
  exact hE.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM') hp)

end Polygon.Transfer.NormalForm.Sectors.Mesh
