import Polygon.OrbitWordParamConeGainMesh

/-! # Rapid decay between supports missing the corner time -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}


theorem Shielded.off_time (H : Y.Shielded Z S w i) (hc : Away C) (hd : Away D)
    (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i),
        a ≤ |cornerTime z (Y.A.edge (w i)) x y - elapsed P S i| →
        ∀ h ∈ Ioc (0:ℝ) 1, ‖Y.slotKernel K z Z C D h (S.label i,w i) x y‖ ≤ M*h^k := by
  obtain ⟨M,hM,hb⟩ := H.time_decay hc hd (k+1)
  refine ⟨M/a^(k+1),by positivity,?_⟩
  filter_upwards [hb] with z hz
  intro K G x hx y hy he h hh
  have hp := hh.1
  have he' := hz G x hx y hy h hh
  rw [abs_div,abs_of_pos hp] at he'
  have ht := (pow_le_pow_left₀ (by positivity : 0 ≤ a/h)
    (div_le_div_of_nonneg_right he hp.le) (k+1)).trans (le_add_of_nonneg_left zero_le_one)
  have hb' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hp.le)
    (norm_nonneg _)).trans he'
  rw [div_pow,pow_succ h] at hb'
  field_simp at hb' ⊢
  exact hb'

end Polygon.Transfer.NormalForm.Sectors.Mesh
