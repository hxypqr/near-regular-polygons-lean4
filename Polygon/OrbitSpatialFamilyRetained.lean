import Polygon.OrbitSpatialFamilyCoupled
import Polygon.OrbitSpatialCoherentRetained

/-! # A uniform approximation on the retained part of the angular test -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap


set_option maxHeartbeats 1600000 in
theorem retained_course (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (I : List (Fin (S.degree+1))) (hi : I ≠ [])
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := courseTime P S I
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V,
      ∀ K : Body, ∀ z ∈ Metric.closedBall (0:space N) d, Arena z K →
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
      ∀ a : Fin (S.degree+1) → Fin Y.A.count, ∃ β : ℂ, ‖β‖ = 1 ∧ ∃ F ∈ U,
        let u := view K z c j (Coherent.Moving.packet g hh x ξ)
        let b := β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))
        ‖Y.course G Z hc hd K z h S a I u - b‖ ≤ M*h^q ∧
        ‖Y.adjointCourse G Z hc hd K z h S a I (mirrorWave u) - mirrorWave b‖ ≤ M*h^q := by
  intro T
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ :=
    course_family_ray G hz hc hd I hi (half_pos hr) (half_pos hσ) (2*B) hV m q
  refine ⟨U,M,hU,hM,d,hd',?_⟩
  filter_upwards [hm] with h he hh g hgin K z hzz hK x ξ hret γ
  obtain ⟨h₁,h₂,ht⟩ := hret
  obtain ⟨c,w,p,v,y,e,j,l,hL,hw,hj,hl,hu,hg⟩ := Coherent.Moving.retained hK ht
  refine ⟨c,w,p,v,y,e,j,l,hL,hw,hj,hl,hg,?_⟩
  intro k
  obtain ⟨β,hβ,F,hF,he'⟩ := he hh g hgin x ξ ⟨h₁.le,h₂⟩ K z hzz hK
    c w p v y e j l hL hw hj hl hu k
  refine ⟨β,hβ,F,hF,he',?_⟩
  rw [course_mirror,← mirror_sub,mirror_norm]
  exact he'

end Polygon.Transfer.NormalForm.Sectors.Mesh
