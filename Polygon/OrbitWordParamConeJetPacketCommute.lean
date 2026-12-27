import Polygon.OrbitWordParamConeJetPacketGateTest

/-! # Exact commutation of the terminal even mask with the truncated odd image -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open SchwartzMap Wall OrbitMark Tail
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}

namespace Moving
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n} {e : Bool}
    {V : Region} {l : Option (Fin n)} {A : ℕ → ℝ} {D : GateMask A} {g : 𝓢(Plane,ℂ)}

lemma GateMask.trim_eq (D : GateMask A) (m : ℕ) (hh : h ∈ Ioc (0:ℝ) 1)
    (y ξ : Plane) (g : 𝓢(Plane,ℂ)) :
    trimPacket (D.apply hh y g) m hh.1 y ξ = D.filter.multiplier (trimPacket g m hh.1 y ξ) := by
  apply Lp.ext
  filter_upwards [trimPacket_ae (D.apply hh y g) m hh.1 y ξ,
    D.filter.clip_ae (trimPacket g m hh.1 y ξ),trimPacket_ae g m hh.1 y ξ] with p hp hp' ht
  refine hp.trans (Eq.trans ?_ hp'.symm)
  rw [ht]
  by_cases hu : (√h)⁻¹ • (p-y) ∈ closedBall 0 (3*packetRadius m h)
  · simpa only [state,trimmed,indicator_of_mem hu] using D.state_eq hh y g ξ p
  simp only [state,trimmed,indicator_of_notMem hu,mul_zero]

lemma GateMask.trim_commute (D : GateMask A) (hh : h ∈ Ioc (0:ℝ) 1)
    (hr : 3*(h^reserve m*h^angleExponent m) < r)
    (hc : InChart z K i e y r l)
    (he : ∀ v, dist v (mirror z i e v) < 4*r → D.filter.f (mirror z i e v) = D.filter.f v)
    (V : Region) (ξ : Plane) (g : 𝓢(Plane,ℂ)) :
    D.filter.multiplier (fold V z l (trimPacket g m hh.1 y ξ)) =
      fold V z l (trimPacket (D.apply hh y g) m hh.1 y ξ) := by
  rw [D.trim_eq]
  cases l with
  | none => exact mask_exchange _ _ _
  | some j =>
    obtain ⟨rfl,hc,_⟩ := hc
    let R := mirror z i e
    let v := trimPacket g m hh.1 y ξ
    have hm : D.filter.multiplier (Region.pull R v) = Region.pull R (D.filter.multiplier v) := by
      apply Lp.ext
      have hR := (Region.preserving R).quasiMeasurePreserving
      filter_upwards [D.filter.clip_ae (Region.pull R v),Region.pull_ae R v,
        Region.pull_ae R (D.filter.clip v),hR.ae (D.filter.clip_ae v),
        hR.ae (trimPacket_ae g m hh.1 y ξ)] with p h₁ h₂ h₃ h₄ h₅
      change D.filter.clip (Region.pull R v) p = Region.pull R (D.filter.clip v) p
      change D.filter.clip v (R p) = D.filter.f (R p) * v (R p) at h₄
      change v (R p) = state (trimmed g m h) h y ξ (R p) at h₅
      rw [h₁,h₃,h₄,h₂,h₅]
      by_cases hp : state (trimmed g m h) h y ξ (R p) = 0
      · simp only [hp,mul_zero]
      have h₀ := (hc (R p) (closedBall_subset_ball hr (state_support_trim _ _ hh.1 y ξ hp))).2
      change dist (R p) (R (R p)) < 4*r at h₀
      rw [show R (R p) = p from mirror_involutive _ _ _ _,dist_comm] at h₀
      rw [he p h₀]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      ((odd_commutator V R D.filter v).trans (by rw [hm,sub_self,norm_zero])))

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
