import Polygon.OrbitSpatialFamilyIterate
import Polygon.OrbitSpatialFamilyMobile

/-! # Uniform propagation across a complete retained passage in either direction -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap


def adjointCourse (Y : Mesh P) (G : EvenFamily hn hR Y.A) (Z : Slab) (hc : Away C) (hd : Away D)
    (K : Body) (z : space N) (h : ℝ) (S : Window.Schedule (P.n+1))
    (a : Fin (S.degree+1) → Fin Y.A.count) (I : List (Fin (S.degree+1))) : Operators Ambient :=
  (I.reverse.map fun i => (G.m z (a i)).multiplier *
    ContinuousLinearMap.adjoint (Y.passes Z hc hd K h S i)).prod

lemma course_mirror (G : EvenFamily hn hR Y.A) (Z : Slab) (hc : Away C) (hd : Away D)
    (K : Body) (z : space N) (h : ℝ) (S : Window.Schedule (P.n+1))
    (a : Fin (S.degree+1) → Fin Y.A.count) (I : List (Fin (S.degree+1))) (u : Ambient) :
    Y.adjointCourse G Z hc hd K z h S a I (mirrorWave u) =
      mirrorWave (Y.course G Z hc hd K z h S a I u) := by
  induction I generalizing u with
  | nil => rfl
  | cons i I ih =>
    have he : Y.adjointCourse G Z hc hd K z h S a (i::I) =
        Y.adjointCourse G Z hc hd K z h S a I * ((G.m z (a i)).multiplier *
          ContinuousLinearMap.adjoint (Y.passes Z hc hd K h S i)) := by simp [adjointCourse]
    rw [he,course_cons,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
      pass_reverse,mirror_twice,mirror_gate G,ih]
    rfl

set_option maxHeartbeats 1600000 in
theorem screen_course (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (I : List (Fin (S.degree+1))) (hi : I ≠ [])
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hB : σ ≤ B)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := courseTime P S I
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V,
      ∀ K : Body, ∀ z ∈ Metric.closedBall (0:space N) d, NearTable z K →
      ∀ (a : Fin N) (J : ℝ), T ≤ J → ∀ x ξ : Plane,
      let γ := h^angleExponent m
      (∀ p ∈ K.pts, r ≤ dist p (point (a+1) z) →
        (angleScreen z a J γ).f p ≠ 1 → dist p x ≤ √h → ∀ κ ∈ Icc σ B,
        σ*γ*(1+‖ξ‖)/(129*(1+B)) ≤
          ‖fderiv ℝ (Angular.phase x ξ (point (a+1) z) (-κ)) p‖) ∨
      (σ/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*B ∧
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
        ‖Y.adjointCourse G Z hc hd K z h S a I (mirrorWave u) - mirrorWave b‖ ≤ M*h^q) := by
  intro T
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ :=
    course_family_ray G hz hc hd I hi (half_pos hr) (half_pos hσ) (2*B) hV m q
  refine ⟨U,M,hU,hM,d,hd',?_⟩
  filter_upwards [hm,Coherent.clearance m (lt_min hr zero_lt_one),
    tube_scales m zero_lt_one] with h he hδ h₀ hh g hgin K z hzz hK a J hJ x ξ γ
  have hp : γ ∈ Ioc (0:ℝ) 1 := ⟨by unfold γ; positivity,by simpa [γ] using h₀.2⟩
  let W := {p : Plane | r ≤ dist p (point (a+1) z)}
  have hb := (angleScreen_spec z a J hp.1).band_cases hK
    (show T ∈ Icc 0 J from ⟨(courseTime_pos (P:=P) hi).le,hJ⟩) hr hp
    (show ∀ p ∈ W, r ≤ dist p (point (a+1) z) from fun _ hp => hp) hδ
  rcases hb σ B hσ hB x ξ with hf|⟨h₁,h₂,ht⟩
  · exact Or.inl (fun p h₁ h₂ => hf p h₂ h₁)
  obtain ⟨c,w,p,v,y,e,j,l,hL,hw,hj,hl,hu,hg⟩ := Coherent.Moving.retained hK.toArena ht
  refine Or.inr ⟨h₁,h₂,c,w,p,v,y,e,j,l,hL,hw,hj,hl,hg,?_⟩
  intro k
  obtain ⟨β,hβ,F,hF,he'⟩ := he hh g hgin x ξ ⟨h₁.le,h₂⟩ K z hzz hK.toArena
    c w p v y e j l hL hw hj hl hu k
  refine ⟨β,hβ,F,hF,he',?_⟩
  rw [course_mirror,← mirror_sub,mirror_norm]
  exact he'

end Polygon.Transfer.NormalForm.Sectors.Mesh
