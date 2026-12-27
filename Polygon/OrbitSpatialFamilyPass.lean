import Polygon.OrbitSpatialFamilyUniform
import Polygon.OrbitSpatialFamilyRay
import Polygon.OrbitSpatialFamilyPacket

/-! # Uniform one-step propagation of a bounded family of Schwartz packets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap

set_option maxHeartbeats 2000000 in
theorem pass_family_ray (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ (K : Body) (z : space N), Arena z K →
      let ρ := min r 1 * h^angleExponent m / 64
      ∀ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v → PhysicalSweep z K p v T w y e →
      diskChart z K p ρ j → diskChart z K y ρ l →
      (∀ t ∈ Icc (0:ℝ) T, ∃ u F v', PhysicalSweep z K p v t u F v' ∧ FlatDisk z K F ρ) →
      ∃ (β : ℂ) (G : 𝓢(Plane,ℂ)), ‖β‖ = 1 ∧ G ∈ U ∧
        ‖β • fold (room K) z l (Coherent.Moving.packet G hh y (‖ξ‖ • e)) -
          Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))‖ ≤ M*h^q := by
  intro T
  let H := (S.label i).bandpass_away hc hd
  let Ops := fun h : ℝ => {L : 𝓢(Plane,ℂ) →L[ℂ] Ambient |
      ∃ (hh : 0 < h) (x ξ : Plane), ‖ξ‖ ∈ Icc σ B ∧ ∃ (K : Body) (z : space N), Arena z K ∧
      let ρ := min r 1 * h^angleExponent m / 64
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ t ∈ Icc (0:ℝ) T, ∃ u F v', PhysicalSweep z K p v t u F v' ∧ FlatDisk z K F ρ) ∧
      ∃ a : Frame σ (scaleBound B T), a.ξ = ξ ∧ a.s = 2*π*√h ∧ a.t = -T*(2*π)^2 ∧
      let E := Shear.Path.iso z (c++w)
      let β := (-1:ℂ)^(c++w).length * (Hexagon.Packet.phase (-T*‖ξ‖/h) * offset E h ξ)
      ∀ g, L g = β • fold (room K) z l
        (Coherent.Moving.packet (rotate E (a.filtered hσ H g)) hh y (‖ξ‖ • e)) -
        Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))}
  have hb (g) : ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ L ∈ Ops h, ‖L g‖ ≤ M*h^q := by
    obtain ⟨M,_,hm⟩ := pass_packet_for hz hc hd i hr hσ B g m q
    refine ⟨M,?_⟩
    filter_upwards [hm] with h he L hL
    obtain ⟨hh,x,ξ,hξ,K,z,hK,c,w,p,v,y,e,j,l,hJ,hw,hj,hl,hf,a,ha,hs,ht,hE⟩ := hL
    rw [hE g]
    exact he hh x ξ hξ K z hK c w p v y e j l hJ hw hj hl hf a ha hs ht
  obtain ⟨M,hM,hm⟩ := ProfileDisk.rapid_family Ops q hb hV
  have hU := turn_bounded (filtered_bounded_family hσ (scaleBound B T) H hV)
  refine ⟨_,M,hU,hM,?_⟩
  filter_upwards [hm,frame_exists hσ B T] with h he hF hh g hg x ξ hξ K z hK ρ c w p v y e j l hJ hw hj hl hf
  obtain ⟨a,ha,hs,hat⟩ := hF T (abs_of_nonneg (elapsed_pos S i).le).le ξ hξ
  let E := Shear.Path.iso z (c++w)
  let β := (-1:ℂ)^(c++w).length * (Hexagon.Packet.phase (-T*‖ξ‖/h) * offset E h ξ)
  let G := rotate E (a.filtered hσ H g)
  refine ⟨β,G,?_,?_,?_⟩
  · simp [β,norm_phase,Coherent.Moving.offset]
  · exact mem_iUnion.mpr ⟨E.toRealLinearIsometryEquiv,_,⟨a,g,hg,rfl⟩,rfl⟩
  let A := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    E.toRealLinearIsometryEquiv.toContinuousLinearEquiv (F:=ℂ)
  let O : 𝓢(Plane,ℂ) →L[ℂ] Ambient :=
    β • ((fold (room K) z l).comp ((packetCLM hh y (‖ξ‖ • e)).comp
      (A.comp (a.filteredCLM hσ H))))
  let I : 𝓢(Plane,ℂ) →L[ℂ] Ambient :=
    (-1:ℂ)^c.length • ((fold (room K) z j).comp
      ((Region.pull (Shear.Path.iso z c)).comp (packetCLM hh x ξ)))
  unfold G
  rw [← Frame.filteredCLM_apply a hσ H g]
  exact he (O - (Y.passes Z hc hd K h S i).comp I)
    ⟨hh,x,ξ,hξ,K,z,hK,c,w,p,v,y,e,j,l,hJ,hw,hj,hl,hf,a,ha,hs,hat,fun g' => by
      rw [← Frame.filteredCLM_apply a hσ H g']
      rfl⟩ g hg

set_option maxHeartbeats 2000000 in
theorem pass_family (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ (K : Body) (z : space N), Arena z K →
      Transport z K r (h^angleExponent m) T x ξ →
      let ρ := min r 1 * h^angleExponent m / 64
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ l : List (Fin N), l.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ r*h^angleExponent m/32 →
        ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*h^angleExponent m/32 <
          ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z l (point j z)) η) z'‖) ∧
      ∃ (β : ℂ) (G : 𝓢(Plane,ℂ)), ‖β‖ = 1 ∧ G ∈ U ∧
        ‖β • fold (room K) z l (Coherent.Moving.packet G hh y (‖ξ‖ • e)) -
          Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))‖ ≤ M*h^q := by
  intro T
  obtain ⟨U,M,hU,hM,hm⟩ := pass_family_ray hz hc hd i hr hσ B hV m q
  refine ⟨U,M,hU,hM,?_⟩
  filter_upwards [hm] with h he hh g hg x ξ hξ K z hK ht ρ
  obtain ⟨c,w,p,v,y,e,j,l,hJ,hw,hj,hl,hf,hu⟩ := Coherent.Moving.retained hK ht
  exact ⟨c,w,p,v,y,e,j,l,hJ,hw,hj,hl,hu,he hh g hg x ξ hξ K z hK c w p v y e j l hJ hw hj hl hf⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
