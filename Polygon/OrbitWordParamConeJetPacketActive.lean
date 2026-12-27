import Polygon.OrbitWordParamConeJetPacketSlots

/-! # Detect a physical point of the active mask from a nonzero terminal pairing -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open SchwartzMap Wall OrbitMark Tail Shear.Billiard
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


namespace Moving

variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {V : Region} {l : Option (Fin n)}
    {x : Plane} {g : 𝓢(Plane,ℂ)}

set_option maxHeartbeats 600000 in
theorem fold_local (hh : 0 < h)
    (hr : 3*(h^reserve m*h^angleExponent m) < r)
    (hc : diskChart z K x r l) (V : Region) (g : 𝓢(Plane,ℂ)) (ξ : Plane) :
    ∀ᵐ p ∂volume, fold V z l (trimPacket g m hh x ξ) p ≠ 0 → dist p x < 5*r := by
  let v := trimPacket g m hh x ξ
  have hs : Function.support (state (trimmed g m h) h x ξ) ⊆ ball x r :=
    (state_support_trim _ _ hh x ξ).trans (closedBall_subset_ball hr)
  have h₀ : 0 < r := lt_trans (by positivity) hr
  cases l with
  | none =>
    let D := Charts.mask (interior V.pts) isOpen_interior.measurableSet
    filter_upwards [D.clip_ae v,trimPacket_ae g m hh x ξ] with p hp hv
    change D.clip v p ≠ 0 → _
    change v p = _ at hv
    rw [hp,hv]
    intro hn
    exact (mem_ball.mp (hs (right_ne_zero_of_mul hn))).trans (by linarith)
  | some j =>
    obtain ⟨p,hp,hx,_⟩ := hc
    let R := Shear.Path.mirrorIso z j
    filter_upwards [V.oddPart_ae R v,trimPacket_ae g m hh x ξ,
      (Region.preserving R).quasiMeasurePreserving.ae (trimPacket_ae g m hh x ξ)] with u hu hv hw
    change V.oddPart R v u ≠ 0 → _
    change v u = _ at hv
    change v (R u) = state (trimmed g m h) h x ξ (R u) at hw
    rw [hu]
    by_cases hi : u ∈ interior V.pts
    · rw [indicator_of_mem hi,hv,hw]
      intro hn
      by_cases ha : state (trimmed g m h) h x ξ u = 0
      · have hb : state (trimmed g m h) h x ξ (R u) ≠ 0 := by
          intro hz
          exact hn (by rw [ha,hz,sub_self])
        have h₁ : R p = p := reflect_fixed hp
        have h₂ : dist (R u) p = dist u p :=
          (congrArg (dist (R u)) h₁.symm).trans (R.dist_eq u p)
        linarith [mem_ball.mp (hs hb),mem_ball.mp hx,dist_triangle u p x,dist_triangle (R u) x p,
          dist_comm p x]
      exact (mem_ball.mp (hs ha)).trans (by linarith)
    rw [indicator_of_notMem hi]
    simp

theorem active_point (hh : 0 < h)
    (hr : 3*(h^reserve m*h^angleExponent m) < r)
    (hc : diskChart z K x r l) {D : FilterMask} {f : Plane → ℂ}
    (ha : (∫ p in interior K.pts, f p * D.multiplier
      (fold V z l (trimPacket g m hh x ξ)) p) ≠ 0) :
    ∃ p ∈ Function.support D.f ∩ interior K.pts, dist p x < 5*r := by
  by_contra hn
  apply ha
  let v := fold V z l (trimPacket g m hh x ξ)
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae (D.clip_ae v),ae_restrict_of_ae (fold_local hh hr hc V g ξ)] with p hp hD hg
  change f p * D.clip v p = 0
  rw [hD]
  by_cases hd : D.f p = 0
  · rw [hd,zero_mul,mul_zero]
  have hz : v p = 0 := by_contra fun h => hn ⟨p,⟨hd,hp⟩,hg h⟩
  rw [hz,mul_zero,mul_zero]

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
