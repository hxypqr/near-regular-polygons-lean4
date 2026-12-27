import Polygon.OrbitWordParamConeSlotExpansion
import Polygon.OrbitWordParamConeSlotSigned

/-! # Fixed physical and temporal radii for reflection expansions -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}


variable {ι : Type} [Fintype ι] [DecidableEq ι]


def Prepared (L : ι → Beam N) (ρ d : ℝ) : Prop :=
  ∀ W : ι → Slab, Narrow L ρ W →
      ∀ a b : ℝ, 0 < a → 0 ≤ b → ∀ k : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ X Y : ι → Plane, Inside L d K X Y → ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ P : ι → ℝ, (∀ i, |P i| ∈ Icc a b) → ∀ T : ι → ℝ,
        ‖(∏ i, (L i).actual (W i) z (X i) (Y i) h (P i) (T i)) - paths L W z X Y h P T‖ ≤
          C*h^k

theorem prepare (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (L : ι → Beam N) (ho : ∀ i, (L i).Ordinary) :
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ Prepared L ρ d :=
  product_approximation h₅ G L ho

lemma Prepared.shrink {L : ι → Beam N} {ρ d r s : ℝ}
    (hp : Prepared L ρ d) (hr : r ≤ ρ) (hs : s ≤ d) : Prepared L r s := by
  intro W hw a b ha hb k
  have hh : Narrow L ρ W := fun i => ⟨(sub_le_sub_left hr _).trans_lt (hw i).1,
    (hw i).2.trans_le (add_le_add_right hr _)⟩
  obtain ⟨C,hC,hc⟩ := hp W hh a b ha hb k
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with z hz
  intro K F X Y hxy
  apply hz F
  intro i
  obtain ⟨hx,hx',hy,hy'⟩ := hxy i
  exact ⟨Metric.closedBall_subset_closedBall hs hx,hx',
    Metric.closedBall_subset_closedBall hs hy,hy'⟩

end Beam

end Polygon.Transfer.NormalForm.Sectors
