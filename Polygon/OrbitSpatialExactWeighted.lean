import Polygon.OrbitSpatialExactProduct

/-! # Product losses before stationary phase

A one-sided product estimate suffices: only the true mixed pulses require
a size bound. The replacement is controlled by the individual errors. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Beam

theorem product_transfer {ι : Type} [Fintype ι] (A E : ι → ℝ)
    (ha : ∀ i, 0 ≤ A i) (he : ∀ i, 0 ≤ E i) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ f g : ι → ℂ,
      (∀ i, ‖f i‖ ≤ A i/h) →
      (∀ i, ‖f i - g i‖ ≤ E i*h^(k+Fintype.card ι+1)) →
      ‖∏ i, f i - ∏ i, g i‖ ≤ M*h^k := by
  obtain ⟨M,hM,hm⟩ := scaled_product A (fun i => E i + A i) E ha
    (fun i => add_nonneg (he i) (ha i)) he k
  refine ⟨M,hM,fun h hh f g hf herr => ?_⟩
  have hb (i : ι) : ‖f i - g i‖ ≤ E i*h^(k+Fintype.card ι) :=
    (herr i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.1.le hh.2
      (Nat.le_succ _)) (he i))
  refine hm h hh f g hf (fun i => ?_) hb
  rw [add_div]
  refine (norm_le_norm_sub_add (g i) (f i)).trans (add_le_add ?_ (hf i))
  rw [norm_sub_rev]
  refine (hb i).trans ((mul_le_of_le_one_right (he i) (pow_le_one₀ hh.1.le hh.2)).trans ?_)
  exact (le_div_iff₀ hh.1).mpr (mul_le_of_le_one_right (he i) hh.2)

end Beam

namespace Mesh

theorem image_transfer (Y : Mesh P) (C D : Cutoff) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) {k : ℕ} {B : ℝ} (hb : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Body) (z : space N) (h : ℝ), 0 < h →
      ∀ F G : Pulse S, Integrable (Y.imageField C D K h S w F) →
      Measurable (Y.imageField C D K h S w G) →
      (∀ v : CycleSpace S.degree, (Y.slotPacket C D K z S w).amplitude v ≠ 0 →
        ‖(∏ i, F i (v.1 (previous i)) (v.1 i) (v.2 i)) -
         (∏ i, G i (v.1 (previous i)) (v.1 i) (v.2 i))‖ ≤ B*h^(k+(S.degree+1))) →
      Integrable (Y.imageField C D K h S w G) ∧
      ‖Y.imageIntegral C D K h S w F - Y.imageIntegral C D K h S w G‖ ≤ A*h^k := by
  obtain ⟨M,hm⟩ := Y.slot_amplitude C D S w
  have hM : 0 ≤ M := (integral_nonneg (fun _ => norm_nonneg _)).trans (hm R 0).2
  refine ⟨M*B,mul_nonneg hM hb,fun K z h hh F G hf hg he => ?_⟩
  obtain ⟨ha,hu⟩ := hm K z
  have hw (v : CycleSpace S.degree) :
      ‖Y.imageField C D K h S w F v - Y.imageField C D K h S w G v‖ ≤
        ‖(Y.slotPacket C D K z S w).amplitude v‖ * (B*h^k) :=
    Beam.weight_bound hb hh k (S.degree+1) _ _ _ (he v)
  have hi : Integrable (Y.imageField C D K h S w G) := by
    refine ((ha.norm.mul_const (B*h^k)).add hf.norm).mono' hg.aestronglyMeasurable ?_
    filter_upwards with v
    refine (norm_le_norm_sub_add _ (Y.imageField C D K h S w F v)).trans ?_
    rw [norm_sub_rev]
    exact add_le_add (hw v) le_rfl
  exact ⟨hi,Beam.weighted_integral ha hu hf hi hb hh k hw⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
