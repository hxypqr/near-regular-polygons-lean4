import Polygon.CapacityModePlanar
import Polygon.CapacityHelmInputs

/-! # Moving classical representatives by odd reflection -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter Topology Strict.Helm
open scoped NNReal ContDiff
attribute [local instance] separable
variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K} {M : LimitModes R}

lemma RegularChart.prolong {Q : Body} {u v : Plane → ℝ} {p : Plane} {c : ℝ} {L : ℝ≥0}
    (h : RegularChart u v p c L) (hp : p ∈ interior Q.pts) :
    RegularChart (Strict.Helm.prolong Q u) (Strict.Helm.prolong Q v) p c L := by
  obtain ⟨s,a,b,d,hs,ha,hb,he⟩ := h
  refine ⟨s ∩ Q.pts,a,b,d,inter_mem hs (mem_interior_iff_mem_nhds.mp hp),
    ha.mono inter_subset_left,hb.mono inter_subset_left,?_⟩
  intro x hx
  rw [prolong_equal Q u hx.2,prolong_equal Q v hx.2]
  exact he x hx.1

namespace Converging
variable (C : Converging F M)

def AwayBounds : Prop :=
  ∀ j, ∀ r > 0, ∃ (c : ℝ) (D : ℝ≥0), 0 < c ∧
    ∀ k, ∀ p ∈ interior (F.outer k).pts, Corner.Away (F.outer k) r p →
      RegularChart (C.u k j) (C.u k 0) p c D

def toModes (ha : C.AwayBounds) : Corner.ContinuousModes F where
  u k j := prolong (F.outer k) (C.u k j)
  v := M.field
  represents k j := by
    filter_upwards [C.ae k j] with p he hp
    exact he.trans (prolong_equal _ _ (interior_subset hp)).symm
  positive k p hp := by
    rw [prolong_equal _ _ (interior_subset hp)]
    exact C.pos k p hp
  continuous k j := (C.lip k j).continuous.continuousOn.congr (prolong_equal _ _)
  smooth k j _ hx hn :=
    (prolong_smooth (F.weakMode_mem k j) (F.weakMode_weak k j) (C.lip k j).continuous
      (C.ae k j) (eigen_nonneg _ _) hx hn).of_le (by decide)
  away j r hr := by
    obtain ⟨c,D,hc,hD⟩ := ha j r hr
    exact ⟨c,D,hc,fun k p hp hh => (hD k p hp hh).prolong hp⟩
  limit_nonzero p hp := (C.field_pos p hp).ne'
  converges j p hp := by
    apply (C.field_tends j p hp).congr'
    filter_upwards [F.near_outer.at_point hp] with i hi
    exact (prolong_equal _ _ (interior_subset hi)).symm

end Converging
end Polygon.Capacity.Dirichlet
