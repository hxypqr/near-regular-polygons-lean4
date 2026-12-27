import Polygon.OrbitSpatialFamilyPass
import Polygon.OrbitSpatialForcingMobile

/-! # Uniform propagation through the terminal gate in both time directions -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap

set_option maxHeartbeats 1000000 in
theorem pass_gated_family (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ K : Body, ∀ z ∈ Metric.closedBall (0:space N) d, Arena z K →
      Transport z K r (h^angleExponent m) T x ξ →
      let ρ := min r 1 * h^angleExponent m / 64
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ l : List (Fin N), l.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ r*h^angleExponent m/32 →
        ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*h^angleExponent m/32 <
          ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z l (point j z)) η) z'‖) ∧
      ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ a : Fin Y.A.count, ∃ F ∈ U,
        ‖(G.m z a).multiplier
          (Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))) -
          β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))‖ ≤ M*h^q := by
  intro T
  obtain ⟨U,M,hU,hM,hm⟩ := pass_family hz hc hd i hr hσ B hV m q
  have hδ : 0 < min r 1/64 := by positivity
  obtain ⟨W,A,hW,hA,d,hd',ha⟩ := uniform_gate G Y.fine.smooth hU m hδ q
  refine ⟨W,M+A,hW,add_nonneg hM hA,d,hd',?_⟩
  filter_upwards [hm,ha,Coherent.Moving.scales hr] with h hp he hu hh g hgin x ξ hξ K z hzz hK ht ρ
  obtain ⟨c,w,p,v,y,e,j,l,J,hw,hj,hl,hg,β,F,hβ,hF,hf⟩ := hp hh g hgin x ξ hξ K z hK ht
  refine ⟨c,w,p,v,y,e,j,l,J,hw,hj,hl,hg,β,hβ,?_⟩
  intro a
  obtain ⟨f,hf',he'⟩ := he z hzz K y l (by rw [div_mul_eq_mul_div]; exact hl)
    ⟨hh,hu.2.1⟩ F hF a
  refine ⟨f,hf',?_⟩
  let u := fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((G.m z a).multiplier (β • u)) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub]
    refine ((G.m z a).clip_le _).trans ?_
    rw [one_mul,norm_sub_rev]
    exact hf
  rw [map_smul,← smul_sub,norm_smul,hβ,one_mul]
  exact he' _ _

set_option maxHeartbeats 1000000 in
theorem screen_gated_family (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hB : σ ≤ B)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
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
      ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ a : Fin Y.A.count, ∃ F ∈ U,
        ‖(G.m z a).multiplier
          (Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))) -
          β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))‖ ≤ M*h^q) := by
  intro T
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ :=
    pass_gated_family G hz hc hd i (half_pos hr) (half_pos hσ) (2*B) hV m q
  refine ⟨U,M,hU,hM,d,hd',?_⟩
  filter_upwards [hm,Coherent.clearance m (lt_min hr zero_lt_one),
    tube_scales m zero_lt_one] with h he hδ h₀ hh g hgin K z hzz hK a J hJ x ξ γ
  have hp : γ ∈ Ioc (0:ℝ) 1 := ⟨by unfold γ; positivity,by simpa [γ] using h₀.2⟩
  let W := {p : Plane | r ≤ dist p (point (a+1) z)}
  have hb := (angleScreen_spec z a J hp.1).band_cases hK
    (show T ∈ Icc 0 J from ⟨(elapsed_pos S i).le,hJ⟩) hr hp
    (show ∀ p ∈ W, r ≤ dist p (point (a+1) z) from fun _ hp => hp) hδ
  rcases hb σ B hσ hB x ξ with hf|⟨h₁,h₂,ht⟩
  · exact Or.inl (fun p h₁ h₂ => hf p h₂ h₁)
  exact Or.inr ⟨h₁,h₂,he hh g hgin x ξ ⟨h₁.le,h₂⟩ K z hzz hK.toArena ht⟩

set_option maxHeartbeats 1000000 in
theorem screen_paired_family (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hB : σ ≤ B)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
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
      ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ a : Fin Y.A.count, ∃ F ∈ U,
        let u := view K z c j (Coherent.Moving.packet g hh x ξ)
        let b := β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))
        ‖(G.m z a).multiplier (Y.passes Z hc hd K h S i u) - b‖ ≤ M*h^q ∧
        ‖(G.m z a).multiplier (ContinuousLinearMap.adjoint (Y.passes Z hc hd K h S i)
          (mirrorWave u)) - mirrorWave b‖ ≤ M*h^q) := by
  intro T
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ := screen_gated_family G hz hc hd i hr hσ hB hV m q
  refine ⟨U,M,hU,hM,d,hd',?_⟩
  filter_upwards [hm] with h he hh g hgin K z hzz hK a J hJ x ξ γ
  rcases he hh g hgin K z hzz hK a J hJ x ξ with hs|⟨h₁,h₂,c,w,p,v,y,e,j,l,hL,hw,hj,hl,hg,β,hβ,hf⟩
  · exact Or.inl hs
  refine Or.inr ⟨h₁,h₂,c,w,p,v,y,e,j,l,hL,hw,hj,hl,hg,β,hβ,?_⟩
  intro k
  obtain ⟨F,hF,hg'⟩ := hf k
  refine ⟨F,hF,hg',?_⟩
  rw [adjoint_gate_gap G]
  exact hg'

end Polygon.Transfer.NormalForm.Sectors.Mesh
