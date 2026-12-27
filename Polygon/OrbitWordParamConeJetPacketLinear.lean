import Polygon.OrbitWordParamConeJetPacketGateTest

/-! # An L¹ estimate for the physical folding operator and discarded envelope tail -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open SchwartzMap Wall OrbitMark Tail
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}

namespace Moving
variable {n : ℕ} [NeZero n] {z : space n} {V : Region} {l : Option (Fin n)} {x : Plane}
    {U : Set Plane} {o : Plane} {L : ℝ} {f : Plane → ℂ} {D : FilterMask}


lemma folded_l1 (V : Region) (z : space n) (l : Option (Fin n))
    {v : Ambient} (hv : Integrable (⇑v) volume) :
    Integrable (⇑(fold V z l v)) volume ∧
    (∫ p, ‖fold V z l v p‖) ≤ 2 * ∫ p, ‖v p‖ := by
  have hp : ∃ R : Plane ≃ᵢ Plane, ∀ᵐ p ∂volume,
      ‖fold V z l v p‖ ≤ ‖v p‖ + ‖v (R p)‖ := by
    cases l with
    | none =>
      refine ⟨IsometryEquiv.refl _,?_⟩
      let D := Charts.mask (interior V.pts) isOpen_interior.measurableSet
      filter_upwards [D.clip_ae v] with p hp
      change ‖D.clip v p‖ ≤ ‖v p‖ + ‖v p‖
      rw [hp]
      change ‖(interior V.pts).indicator (fun _ => (1:ℂ)) p * v p‖ ≤ _
      by_cases hx : p ∈ interior V.pts
      · rw [indicator_of_mem hx,one_mul]
        exact le_add_of_nonneg_right (norm_nonneg _)
      rw [indicator_of_notMem hx,zero_mul,norm_zero]
      positivity
    | some i =>
      let R := Shear.Path.mirrorIso z i
      refine ⟨R,?_⟩
      filter_upwards [V.oddPart_ae R v] with p hp
      change ‖V.oddPart R v p‖ ≤ _
      rw [hp]
      by_cases hx : p ∈ interior V.pts
      · rw [indicator_of_mem hx]
        exact norm_sub_le _ _
      rw [indicator_of_notMem hx,norm_zero]
      positivity
  obtain ⟨R,hR⟩ := hp
  have hi : Integrable (fun p => ‖v (R p)‖) := (Region.preserving R).integrable_comp_of_integrable hv.norm
  have hj : Integrable (fun p => ‖v p‖ + ‖v (R p)‖) := hv.norm.add hi
  have hu := hj.mono' (Lp.stronglyMeasurable (fold V z l v)).aestronglyMeasurable hR
  refine ⟨hu,(integral_mono_ae hu.norm hj hR).trans_eq ?_⟩
  rw [integral_add hv.norm hi,(Region.preserving R).integral_comp
    R.toHomeomorph.measurableEmbedding (fun p => ‖v p‖),two_mul]

theorem folded_tail {S : Set 𝓢(Plane,ℂ)} (hs : Bornology.IsVonNBounded ℂ S)
    (m : ℕ) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, ∀ h ∈ Ioc (0:ℝ) 1, ∀ hh : 0 < h, ∀ x ξ : Plane,
    ∀ (V : Region) (z : space n) (l : Option (Fin n)),
    let v := fold V z l (packet g hh x ξ)
    let w := fold V z l (trimPacket g m hh x ξ)
    Integrable (⇑w) volume ∧ Integrable (⇑(v-w)) volume ∧
      (∫ p, ‖(v-w) p‖) ≤ C*h^q := by
  obtain ⟨k,_,hk⟩ := sufficient_order (reserve_pos m) 0 q
  rw [add_zero] at hk
  obtain ⟨M,hM,hm⟩ := bounded_packets hs 0 k
  have hw : 0 ≤ ∫ y, weight y := integral_nonneg weight_nonneg
  refine ⟨2*M*(∫ y, weight y),by positivity,?_⟩
  intro g hg h hu hh x ξ V z l v w
  have hi : Integrable (⇑(trimPacket g m hh x ξ)) :=
    (trimmed_state_integrable g m hh x ξ).congr (trimPacket_ae g m hh x ξ).symm
  refine ⟨(folded_l1 V z l hi).1,?_⟩
  have he : v-w = fold V z l (packet g hh x ξ - trimPacket g m hh x ξ) :=
    (map_sub (fold V z l) _ _).symm
  rw [he]
  have hs' : ⇑(packet g hh x ξ - trimPacket g m hh x ξ) =ᵐ[volume]
      fun p => state g h x ξ p - state (trimmed g m h) h x ξ p := by
    filter_upwards [Lp.coeFn_sub (packet g hh x ξ) (trimPacket g m hh x ξ),
      packet_ae g hh x ξ,trimPacket_ae g m hh x ξ] with p hu hv ht
    rw [hu,Pi.sub_apply,hv,ht]
  have hj : Integrable (⇑(packet g hh x ξ - trimPacket g m hh x ξ)) :=
    ((state_integrable g hh x ξ).sub (trimmed_state_integrable g m hh x ξ)).congr hs'.symm
  obtain ⟨h₁,h₂⟩ := folded_l1 V z l hj
  refine ⟨h₁,h₂.trans ?_⟩
  have h₃ : (∫ p, ‖(packet g hh x ξ - trimPacket g m hh x ξ) p‖) =
      ∫ p, ‖state g h x ξ p - state (trimmed g m h) h x ξ p‖ := by
    apply integral_congr_ae
    filter_upwards [hs'] with p h₃
    exact congrArg norm h₃
  rw [h₃]
  refine (mul_le_mul_of_nonneg_left (state_trim_l1 (hm g hg m h) hM hh hu.2 hk x ξ)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ ≤ 2 * (1 * (M*h^q) * ∫ u, weight u) := by
      gcongr
      exact Real.sqrt_le_one.mpr hu.2
    _ = _ := by ring

end Moving
end Polygon.Transfer.NormalForm.Sectors.Coherent
