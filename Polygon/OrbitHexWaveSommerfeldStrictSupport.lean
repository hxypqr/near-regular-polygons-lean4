import Polygon.OrbitHexWaveSommerfeldStrictControl
import Polygon.OrbitRouteStrictMasks

/-! Uniform decay on the moving supports of both sheets at a shielded visit. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set Metric CornerRate Hexagon.Packet
open scoped ContDiff


lemma compact_density {U : Set Rays} (hU : IsCompact U) (hl : ∀ z ∈ U, Legal z.1) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedFDeriv ℝ k Cone.density (z.1,t)‖ ≤ C * exp (-a*t) := by
  have hD := hU.image continuous_fst
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hb : 0 < max 0 B + 1 := by positivity
  let a := π/(max 0 B + 1)
  have he {θ} (hθ : θ ∈ Prod.fst '' U) : Legal θ ∧ a < π/θ.1 := by
    obtain ⟨z,hz,rfl⟩ := hθ
    refine ⟨hl z hz,div_lt_div_of_pos_left pi_pos (hl z hz).positive ?_⟩
    exact ((le_abs_self _).trans ((hB _ ⟨z,hz,rfl⟩).trans
      (le_max_right 0 B))).trans_lt (lt_add_one _)
  refine ⟨a,div_pos pi_pos hb,fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := density_decay_compact hD he k
  exact ⟨C,hC,fun z hz => h _ ⟨z,hz,rfl⟩⟩

lemma compact_weight {U : Set Rays} (hU : IsCompact U) (hl : ∀ z ∈ U, Legal z.1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t →
      |Sector.Radial.weight z.1.1 z.1.2 t| ≤ C := by
  obtain ⟨a,ha,h⟩ := compact_density hU hl
  obtain ⟨C,hC,h⟩ := h 0
  refine ⟨C,hC,fun z hz t ht => ?_⟩
  have hh := h z hz t ht
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_of_le_one_right hC (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht)))

variable {T d : ℝ} {U : Set Rays}

lemma Slab.StrictBand.weight_le (H : Slab.StrictBand T d U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t →
      |Sector.Radial.weight z.1.1 z.1.2 t| ≤ C :=
  compact_weight H.compact (fun z hz => (H.valid z hz).1)

lemma compact_radii (hU : IsCompact U) (h : ∀ z ∈ U, 0 < z.2.1 ∧ 0 < z.2.2) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ U, a ≤ z.2.1 ∧ a ≤ z.2.2 := by
  rcases U.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1,one_pos,by simp⟩
  let f := fun z : Rays => min z.2.1 z.2.2
  obtain ⟨z,hz,hh⟩ := hU.exists_isMinOn hn (show Continuous f by unfold f;fun_prop).continuousOn
  exact ⟨f z,lt_min (h z hz).1 (h z hz).2,fun y hy => le_min_iff.mp (hh hy)⟩

lemma Slab.StrictBand.radii (H : Slab.StrictBand T d U) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ U, a ≤ z.2.1 ∧ a ≤ z.2.2 :=
  compact_radii H.compact (fun z hz => (H.valid z hz).2)

end Polygon.Transfer.NormalForm.Cone

namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window CornerPlan
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}

lemma Shielded.compact_visits (H : Y.Shielded Z S w i) :
    ∃ U : Set Rays, IsCompact U ∧ (∀ z ∈ U, Legal z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2) ∧
      ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i),
        ∀ b, readings (Y.A.edge (w i)) x y z b ∈ U := by
  obtain ⟨_,V,_,hV,hv⟩ := H
  refine ⟨V false ∪ V true,(hV false).compact.union (hV true).compact,?_,?_⟩
  · rintro z (hz|hz)
    · exact (hV false).valid z hz
    exact (hV true).valid z hz
  filter_upwards [hv] with z hz x hx y hy b
  cases b
  · exact .inl (hz x hx y hy false)
  exact .inr (hz x hx y hy true)

theorem Shielded.density_decay (H : Y.Shielded Z S w i) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N),
      ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i), ∀ b, ∀ t : ℝ, 0 ≤ t →
        ‖iteratedFDeriv ℝ k Cone.density ((readings (Y.A.edge (w i)) x y z b).1,t)‖ ≤
          C * exp (-a*t) := by
  obtain ⟨U,hU,hl,h⟩ := H.compact_visits
  obtain ⟨a,ha,hk⟩ := compact_density hU (fun z hz => (hl z hz).1)
  refine ⟨a,ha,fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := hk k
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hz x hx y hy b
  exact hc _ (hz x hx y hy b)

theorem Shielded.weight_le (H : Y.Shielded Z S w i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N),
      ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i), ∀ b, ∀ t : ℝ, 0 ≤ t →
        let θ := (readings (Y.A.edge (w i)) x y z b).1
        |Sector.Radial.weight θ.1 θ.2 t| ≤ C := by
  obtain ⟨U,hU,hl,h⟩ := H.compact_visits
  obtain ⟨C,hC,hc⟩ := compact_weight hU (fun z hz => (hl z hz).1)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hz x hx y hy b
  exact hc _ (hz x hx y hy b)

theorem Shielded.radii (H : Y.Shielded Z S w i) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ z in 𝓝 (0:space N),
      ∀ x ∈ Y.A.supports (w (previous i)), ∀ y ∈ Y.A.supports (w i), ∀ b,
        let v := readings (Y.A.edge (w i)) x y z b
        a ≤ v.2.1 ∧ a ≤ v.2.2 := by
  obtain ⟨U,hU,hl,h⟩ := H.compact_visits
  obtain ⟨a,ha,hc⟩ := compact_radii hU (fun z hz => (hl z hz).2)
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with z hz x hx y hy b
  exact hc _ (hz x hx y hy b)

end Polygon.Transfer.NormalForm.Sectors.Mesh

