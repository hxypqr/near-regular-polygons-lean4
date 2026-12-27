import Polygon.OrbitHexWaveSommerfeldAnnulusSpread

/-! Uniform Schur and squared Hilbert--Schmidt bounds on a shielded slot.
The estimate holds at arbitrary angular centers and all positive half-widths. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Set Tail Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {R M h T δ : ℝ} {K : SpatialKernel} {A : Operators Ambient} {F : Plane → Plane}

def budget (R M : ℝ) :=
  M*mass R*π + 5*M^2*mass R*R^2*π^2 + M*mass R + 5*M^2*mass R*R^2

lemma budget_pos (hr : 0 < R) (hm : 0 < M) : 0 < budget R M := by
  have := mass_pos hr
  unfold budget
  positivity

private lemma square_up {u v : ℝ} (h : Square A u) (hu : u ≤ v) : Square A v :=
  fun ι b => ⟨(h ι b).1,(h ι b).2.trans hu⟩

theorem Spread.estimates (H : Spread F δ R h T M K) (hk : Controlled K) (ha : Acts K A) :
    ‖A‖ ≤ budget R M ∧ Square A (budget R M/h) ∧
      ∀ a : ℝ, 0 < a → ∀ b b' : ℝ, ∀ u v : FilterMask, Slice u F a b → Slice v F a b' →
        ‖u.multiplier * A * v.multiplier‖ ≤ budget R M*a ∧
          Square (u.multiplier * A * v.multiplier) (budget R M*a^2/h) := by
  have hr := H.radius
  have hm := H.cost
  have he := mass_pos hr
  have hh := H.step.1
  have h₁ : 0 ≤ M*mass R*π := by positivity
  have h₂ : 0 ≤ 5*M^2*mass R*R^2*π^2 := by positivity
  have h₃ : 0 ≤ M*mass R := by positivity
  have h₄ : 0 ≤ 5*M^2*mass R*R^2 := by positivity
  refine ⟨(H.whole.norm hk ha).trans ?_,square_up (H.whole.square hk ha) ?_,?_⟩
  · unfold budget
    linarith
  · exact div_le_div_of_nonneg_right (by unfold budget;linarith) hh.le
  intro a hw b b' u v hu hv
  have hc := H.cut hw hu hv
  have hs := tint_control hu.toMask hv.toMask hk
  have ht := tint_acts u v ha
  refine ⟨(hc.norm hs ht).trans ?_,square_up (hc.square hs ht) ?_⟩
  · exact mul_le_mul_of_nonneg_right (by unfold budget;linarith) hw.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold budget;linarith) (sq_nonneg _)) hh.le

end Polygon.Transfer.NormalForm.Sectors.Annulus

namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}

theorem Shielded.schur (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → Y.A.Valid K (displaced z) P.radius → ∀ h ∈ Ioc (0:ℝ) 1,
      let X := (Y.A.supportMask (w (previous i))).multiplier *
        Y.slotOp z Z C D h (S.label i,w i)
      ‖X‖ ≤ B ∧ Square X (B/h) ∧
        ∀ a : ℝ, 0 < a → ∀ b b' : ℝ, ∀ u v : FilterMask,
          Annulus.Slice u (centerFrame z (Y.A.edge (w i))) a b →
          Annulus.Slice v (centerFrame z (Y.A.edge (w i))) a b' →
          ‖u.multiplier * X * v.multiplier‖ ≤ B*a ∧
            Square (u.multiplier * X * v.multiplier) (B*a^2/h) := by
  obtain ⟨M,B,hM,hB,he⟩ := H.spread hc hd
  refine ⟨_,budget_pos hB hM,?_⟩
  filter_upwards [he] with z h₀
  intro K G hv h hh
  obtain ⟨hk,ha⟩ := Y.slot_kernels hv G hz hc hd hh.1 (S.label i,w i)
  exact (h₀ G h hh).estimates (gate_control (support_mask ..) hk) (gate_acts _ ha)

end Polygon.Transfer.NormalForm.Sectors.Mesh

