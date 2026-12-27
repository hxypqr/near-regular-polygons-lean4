import Polygon.OrbitSpatialExactFactors
import Polygon.OrbitSpatialExactIntegral

/-! # Replacement of all strict factors in the normalized moving amplitude

The estimate is stated on the true spatial and spectral support. In
particular, the error does not grow with inverse powers of the scale as
the number of direct slots increases. This is an amplitude estimate
before integration and before restoring the explicit prefactor. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}

variable {d : ℝ}

theorem product_error_first {ι : Type} [Fintype ι] {M : ι → ℝ}
    (hm : ∀ i, 0 ≤ M i) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ f g : ι → ℂ,
      (∀ i, ‖g i‖ ≤ M i ∧ ‖f i - g i‖ ≤ M i*h) →
      ‖∏ i, f i - ∏ i, g i‖ ≤ A*h := by
  obtain ⟨A,hA,ha⟩ := Cone.product_error (Finset.univ : Finset ι) (fun i => M i + M i) M
    (fun i => add_nonneg (hm i) (hm i)) hm
  refine ⟨A,hA,fun h hh f g hf => ?_⟩
  rw [mul_comm,←inv_mul_le_iff₀ hh.1]
  apply ha _ (inv_nonneg.mpr hh.1.le)
  · intro i
    exact (norm_le_norm_sub_add (f i) (g i)).trans
      (add_le_add ((hf i).2.trans (mul_le_of_le_one_right (hm i) hh.2)) (hf i).1)
  · exact fun i => (hf i).1.trans (le_add_of_nonneg_right (hm i))
  · intro i
    rw [inv_mul_le_iff₀ hh.1,mul_comm]
    exact (hf i).2

theorem symbol_product_error (H : ∀ i, i ∉ J → Y.Shielded Z S w i)
    (hD : Surrounds D C) (X : Fin (S.degree+1) → Plane) (l : Fin (S.degree+1) → Beam.Image)
    (hd : 0 < d) (U : ℝ) :
    let A := beams (Y.A.edge ∘ w) (elapsed P S) X
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ h ∈ Ioc (0:ℝ) 1, ∀ v : CycleSpace S.degree,
        (Y.slotPacket C D K z S w).amplitude v ≠ 0 →
        (∀ i ∈ J, Beam.pathLength A J z l i (v.1 (previous i)) (v.1 i) ∈ Icc d U) →
        ‖Y.symbolProduct Z S w X J l z h v - Y.principalProduct Z S w X J l z h v‖ ≤ M*h := by
  intro A
  obtain ⟨a,b,ha,_,hab⟩ := bandpass_interval hD
  choose M hM hm using fun i => normalized_factor (H i) X l hd U ha b
  obtain ⟨B,hB,hb⟩ := product_error_first hM
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_all.mpr hm] with z hz
  intro K G h hh v hv hu
  have hs := Y.slot_support hv
  apply hb h hh
  intro i
  rw [Beam.fullFactor,add_sub_cancel_left]
  exact hz i G _ (hs (previous i)).2.1 (hs (previous i)).1 _ (hs i).2.1 (hs i).1
    (hu i) h hh _ (hab _ _ (hs i).2.2)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
