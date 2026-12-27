import Polygon.OrbitRouteMovingRapid

/-! # Commuting a moving gate through the odd image of a propagated packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory
open Hexagon.Packet Hexagon.Packet.Spectral Tail
open scoped SchwartzMap
variable {S : Set 𝓢(Plane,ℂ)} {b : ℝ}

theorem packet_commute (hs : Bornology.IsVonNBounded ℂ S) (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) (x ξ : Plane)
      (e : Plane ≃ᵢ Plane) (F : FilterMask),
      (∀ p, dist (e p) x < b*h^angleExponent m → F.f p = F.f (e p)) →
      ‖F.multiplier (Region.pull e (packet g hh.1 x ξ)) -
        Region.pull e (F.multiplier (packet g hh.1 x ξ))‖ ≤ M*h^q := by
  obtain ⟨C,hC,hc⟩ := state_tail hs m hb q
  refine ⟨2*C*weightCost,by unfold weightCost; positivity,?_⟩
  intro g hg h hh x ξ e F he
  let v := packet g hh.1 x ξ
  have h₀ := hh.1
  rw [mul_right_comm _ weightCost]
  apply lp_dominating e x
  have hp := (Region.preserving e).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (F.multiplier (Region.pull e v)) (Region.pull e (F.multiplier v)),
    F.clip_ae (Region.pull e v),Region.pull_ae e v,Region.pull_ae e (F.multiplier v),
    hp.ae (F.clip_ae v),F.bounded,hp.ae F.bounded,hp.ae (packet_ae g hh.1 x ξ)]
    with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change v (e p) = state g h x ξ (e p) at h₈
  change F.clip v (e p) = F.f (e p) * v (e p) at h₅
  change ‖F.f (e p)‖ ≤ 1 at h₇
  rw [h₁,Pi.sub_apply,h₄]
  change ‖F.clip (Region.pull e v) p - F.clip v (e p)‖ ≤ _
  rw [h₂,h₅,h₃,h₈,←sub_mul,norm_mul]
  rcases lt_or_ge (dist (e p) x) (b*h^angleExponent m) with hv|hv
  · rw [he p hv,sub_self,norm_zero,zero_mul]
    exact mul_nonneg (by positivity) (weight_nonneg _)
  refine le_trans (mul_le_mul ((norm_sub_le _ _).trans (show ‖F.f p‖ + ‖F.f (e p)‖ ≤ 2 by
    linarith)) (hc g hg h hh x ξ _ hv) (norm_nonneg _) (by norm_num)) ?_
  exact le_of_eq (by ring)

lemma mask_exchange (F G : FilterMask) (v : Ambient) :
    F.multiplier (G.multiplier v) = G.multiplier (F.multiplier v) := by
  apply Lp.ext
  filter_upwards [F.clip_ae (G.clip v),G.clip_ae (F.clip v),F.clip_ae v,G.clip_ae v]
    with p h₁ h₂ h₃ h₄
  change F.clip (G.clip v) p = G.clip (F.clip v) p
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

lemma odd_commutator (V : Region) (e : Plane ≃ᵢ Plane) (F : FilterMask) (v : Ambient) :
    ‖F.multiplier (V.oddPart e v) - V.oddPart e (F.multiplier v)‖ ≤
      ‖F.multiplier (Region.pull e v) - Region.pull e (F.multiplier v)‖ := by
  let G := Charts.mask (interior V.pts) isOpen_interior.measurableSet
  change ‖F.multiplier (G.multiplier (v-Region.pull e v)) -
    G.multiplier (F.multiplier v-Region.pull e (F.multiplier v))‖ ≤ _
  rw [mask_exchange F G,←map_sub,map_sub (F.multiplier),sub_sub_sub_cancel_left,norm_sub_rev]
  exact (G.clip_le _).trans (by rw [one_mul])

theorem GateMask.odd_packet (hs : Bornology.IsVonNBounded ℂ S) (m : ℕ)
    (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) (x ξ : Plane)
      (V : Region) (e : Plane ≃ᵢ Plane) {C : ℕ → ℝ} (F : GateMask C),
      (∀ p, dist (e p) x < b*h^angleExponent m → F.filter.f p = F.filter.f (e p)) →
      ‖F.filter.multiplier (V.oddPart e (packet g hh.1 x ξ)) -
        V.oddPart e (packet (F.apply hh x g) hh.1 x ξ)‖ ≤ M*h^q := by
  obtain ⟨M,hm,hM⟩ := packet_commute hs m hb q
  refine ⟨M,hm,?_⟩
  intro g hg h hh x ξ V e C F he
  rw [F.packet_eq hh x g ξ]
  exact (odd_commutator V e _ _).trans (hM g hg h hh x ξ e _ he)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

