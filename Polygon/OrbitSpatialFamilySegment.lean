import Polygon.OrbitSpatialFamilyPass

/-! # Estimates for a prescribed segment with a moving gate at its end -/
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
theorem pass_gated_family_ray (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ K : Body, ∀ z ∈ Metric.closedBall (0:space N) d, Arena z K →
      let ρ := min r 1 * h^angleExponent m / 64
      ∀ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v → PhysicalSweep z K p v T w y e →
      diskChart z K p ρ j → diskChart z K y ρ l →
      (∀ t ∈ Icc (0:ℝ) T, ∃ u F v', PhysicalSweep z K p v t u F v' ∧ FlatDisk z K F ρ) →
      ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ a : Fin Y.A.count, ∃ F ∈ U,
        ‖(G.m z a).multiplier
          (Y.passes Z hc hd K h S i (view K z c j (Coherent.Moving.packet g hh x ξ))) -
          β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))‖ ≤ M*h^q := by
  intro T
  obtain ⟨U,M,hU,hM,hm⟩ := pass_family_ray hz hc hd i hr hσ B hV m q
  have hδ : 0 < min r 1/64 := by positivity
  obtain ⟨V,A,hV,hA,d,hd',ha⟩ := uniform_gate G Y.fine.smooth hU m hδ q
  refine ⟨V,M+A,hV,add_nonneg hM hA,d,hd',?_⟩
  filter_upwards [hm,ha,Coherent.Moving.scales hr] with h hp he hu hh g hg x ξ hξ K z hzz hK ρ c w p v y e j l J hw hj hl hf'
  obtain ⟨β,F,hβ,hF,hf⟩ := hp hh g hg x ξ hξ K z hK c w p v y e j l J hw hj hl hf'
  refine ⟨β,hβ,?_⟩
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

end Polygon.Transfer.NormalForm.Sectors.Mesh
