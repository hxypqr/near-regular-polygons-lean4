import Polygon.OrbitWordParamConeGainOff

/-! # A pure Cauchy envelope on moving strict physical slots -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}


/-- The time leakage can be dominated solely by the Cauchy peak. -/
theorem Shielded.localized (H : Y.Shielded Z S w i) (hc : Away C) (hd : Away D) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i), ∀ h ∈ Ioc (0:ℝ) 1,
        ‖Y.slotKernel K z Z C D h (S.label i,w i) x y‖ ≤ M *
          CornerRate.Angle.Sommerfeld.cauchy h
            (cornerTime z (Y.A.edge (w i)) x y - elapsed P S i) := by
  obtain ⟨M,hM,hb⟩ := H.time_decay hc hd 2
  refine ⟨M/4,by positivity,?_⟩
  filter_upwards [hb] with z hz
  intro K G x hx y hy h hh
  have hp := hh.1
  have he := hz G x hx y hy h hh
  rw [sq_abs] at he
  rw [CornerRate.Angle.Sommerfeld.cauchy,inv_mul_eq_div,← mul_assoc,
    show M/4*(4/h) = M/h by field_simp,← div_eq_mul_inv,
    div_div,le_div_iff₀ (by positivity),mul_comm]
  exact he

end Polygon.Transfer.NormalForm.Sectors.Mesh
