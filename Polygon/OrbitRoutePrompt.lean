import Polygon.OrbitRoutePulseBound
import Polygon.OrbitRouteStrictMasks

/-! # The signed strict front on the entire support of both masks -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window CornerPlan
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {i : Fin N}

def tipCoefficient (i : Fin N) (x y : Plane) (z : space N) :=
  (leading (readings i x y z false).1 - leading (readings i x y z true).1) /
    √(dist x (point (i+1) z) * dist y (point (i+1) z))

def tipFront (W : Slab) (i : Fin N) (x y : Plane) (z : space N) (h p t : ℝ) : ℂ :=
  let u := cornerTime z i x y
  phase (p/h*(u-t)) * (↑(tipCoefficient i x y z) * W.windowWeight u)

theorem tip_front (W : Slab) (i : Fin N) (x y : Plane) (z : space N) (h p t : ℝ) :
    tipFront W i x y z h p t = W.prompt (readings i x y z false) h p t -
      W.prompt (readings i x y z true) h p t := by
  simp only [tipFront,tipCoefficient,cornerTime,prompt,readings,physicalRays,point_lens,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_inv]
  ring

namespace Mesh
variable {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {a : Fin (S.degree+1)}

def principal (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (z : space N) (h : ℝ) : Pulse S :=
  fun i x y p => tipFront (Y.slotApertures Z S i) (Y.A.edge (w i)) x y z h p (elapsed P S i)

theorem Shielded.principal (H : Y.Shielded Z S w a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous a)), x ∈ interior K.pts →
      ∀ y ∈ Y.A.supports (w a), y ∈ interior K.pts → ∀ h p t : ℝ,
      |p/h| * ‖wallKernel (Y.slotApertures Z S a) (Y.A.edge (w a)) z x y h p t -
        tipFront (Y.slotApertures Z S a) (Y.A.edge (w a)) x y z h p t‖ ≤ C := by
  obtain ⟨d,V,hw,hV,hv⟩ := H
  obtain ⟨A,hA,ha⟩ := (hV false).lagged hw
  obtain ⟨B,hB,hb⟩ := (hV true).lagged hw
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hv] with z hz
  intro K G x hx hx' y hy hy' h p t
  let i := Y.A.edge (w a)
  have he := (in_sector G i x).mp (interior_mono (body_sector G _) hx')
  have hf := (in_sector G i y).mp (interior_mono (body_sector G _) hy')
  rw [wallKernel,tip_front,CornerRate.Sector.Test.weak_pair_split _
    (G.gap i) he hf,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (ha _ (hz x hx y hy false) h p t) (hb _ (hz x hx y hy true) h p t)

theorem Shielded.leading (H : Y.Shielded Z S w a)
    {J : Finset (Fin (S.degree+1))} (hi : a ∉ J) (X : Fin (S.degree+1) → Plane)
    (l : Fin (S.degree+1) → Beam.Image) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous a)), x ∈ interior K.pts →
      ∀ y ∈ Y.A.supports (w a), y ∈ interior K.pts → ∀ h p : ℝ, 0 < h → ε ≤ p →
        ‖Y.partialPath Z S (beams (Y.A.edge ∘ w) (elapsed P S) X) J z h l a x y p -
          Y.principal Z S w z h a x y p‖ ≤ C*h := by
  obtain ⟨C,hC,h⟩ := H.principal
  refine ⟨C/ε,by positivity,?_⟩
  filter_upwards [h] with z hz
  intro K G x hx hx' y hy hy' u p hu hp
  have hb := hz G x hx hx' y hy hy' u p (elapsed P S a)
  rw [abs_of_pos (div_pos (hε.trans_le hp) hu),div_mul_eq_mul_div,div_le_iff₀ hu] at hb
  rw [partialPath,Beam.mixed,if_neg hi,Beam.actual,Temporal.bare_eq,
    div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm]
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hb

end Mesh
end Polygon.Transfer.NormalForm.Sectors
