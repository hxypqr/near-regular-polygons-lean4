import Polygon.OrbitSpatialFamilyCourse
import Polygon.OrbitSpatialFamilySplit
import Polygon.OrbitSpatialFamilyGateSeam

/-! # Propagation along an arbitrary finite sequence on one physical sweep

At a wall hit the continuation uses the inward velocity. The chart at a cut
is shared by the two consecutive steps. Each step has its own band and gate. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap


set_option maxHeartbeats 2400000 in
theorem course_family_ray (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (I : List (Fin (S.degree+1))) (hi : I ≠ [])
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := courseTime P S I
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ K : Body, ∀ z ∈ Metric.closedBall (0:space N) d, Arena z K →
      let ρ := min r 1 * h^angleExponent m / 64
      ∀ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v → PhysicalSweep z K p v T w y e →
      diskChart z K p ρ j → diskChart z K y ρ l →
      (∀ t ∈ Icc (0:ℝ) T, ∃ u F v', PhysicalSweep z K p v t u F v' ∧ FlatDisk z K F ρ) →
      ∀ a : Fin (S.degree+1) → Fin Y.A.count, ∃ β : ℂ, ‖β‖ = 1 ∧ ∃ F ∈ U,
        ‖Y.course G Z hc hd K z h S a I (view K z c j (Coherent.Moving.packet g hh x ξ)) -
          β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))‖ ≤ M*h^q := by
  induction I generalizing V with
  | nil => contradiction
  | cons i I ih =>
    obtain ⟨U,M,hU,hM,d,hd',hm⟩ := pass_gated_family_ray G hz hc hd i hr hσ B hV m q
    by_cases hI : I = []
    · subst I
      intro T
      refine ⟨U,M,hU,hM,d,hd',?_⟩
      filter_upwards [hm] with h he hh g hg x ξ hξ K z hzz hK ρ c w p v y e j l J hw hj hl hf a
      have ht : T = elapsed P S i := by simp [T,courseTime]
      rw [ht] at hw hf
      obtain ⟨β,hβ,hb⟩ := he hh g hg x ξ hξ K z hzz hK c w p v y e j l J hw hj hl hf
      refine ⟨β,hβ,?_⟩
      simpa only [course,List.reverse_singleton,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,mul_apply_eq_comp] using hb (a i)
    obtain ⟨W,A,hW,hA,d',hd'',ha⟩ := ih hI hU
    obtain ⟨L,hL,hb⟩ := course_bound (Y:=Y) G Z hc hd S I
    intro T
    have hs := courseTime_pos (P:=P) hI
    have ht : T = elapsed P S i + courseTime P S I := by simp [T,courseTime]
    have hle : elapsed P S i ≤ T := ht.symm ▸ le_add_of_nonneg_right hs.le
    refine ⟨W,L*M+A,hW,by positivity,min d d',lt_min hd' hd'',?_⟩
    filter_upwards [hm,ha] with h he he' hh g hg x ξ hξ K z hzz hK ρ c w p v y e j l J hw hj hl hf a
    obtain ⟨f,u,p',v',_,hf₁,hf₂⟩ := hw.split (elapsed_pos S i).le hle
    rw [show T - elapsed P S i = courseTime P S I by linarith] at hf₂
    obtain ⟨_,_,_,ht₁,ht₂⟩ := hf _ ⟨(elapsed_pos S i).le,hle⟩
    rw [← (hf₁.unique_position hK ht₁).1] at ht₂
    obtain ⟨b,hb'⟩ := chart_of_flat ht₂
    obtain ⟨β,hβ,hβ'⟩ := he hh g hg x ξ hξ K z (Metric.closedBall_subset_closedBall
      (min_le_left _ _) hzz) hK c f p v p' v' j b J hf₁ hj hb' (fun t h => hf t ⟨h.1,h.2.trans hle⟩)
    obtain ⟨F,hF,hg'⟩ := hβ' (a i)
    have hv : ‖v'‖ = 1 := hf₁.speed.trans J.direction
    have hx : ‖‖ξ‖ • v'‖ = ‖ξ‖ := by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
    have hJ := hf₂.direct hK hs hv (hσ.trans_le hξ.1)
    obtain ⟨γ,hγ,F',hF',hg''⟩ := he' hh F hF p' (‖ξ‖ • v') (hx.symm ▸ hξ) K z
      (Metric.closedBall_subset_closedBall (min_le_right _ _) hzz) hK [] u p' v' y e b l
      hJ hf₂ hb' hl (hf₁.flat_after hf₂ hK ht.ge hf) a
    rw [view_empty,hx] at hg''
    refine ⟨β*γ,by rw [norm_mul,hβ,hγ,one_mul],F',hF',?_⟩
    rw [course_cons,mul_apply_eq_comp,mul_apply_eq_comp]
    exact course_budget (hb K z h a) hβ hg' hg''

end Polygon.Transfer.NormalForm.Sectors.Mesh
