import Polygon.OrbitWordParamConeSlotProduct

/-! # Pointwise reduction of the entire retarded slot product to reflection words -/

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


def Narrow (L : ι → Beam N) (ρ : ℝ) (W : ι → Slab) : Prop :=
  ∀ i, (L i).time-ρ < (W i).lo ∧ (W i).hi < (L i).time+ρ

def Inside (L : ι → Beam N) (d : ℝ) (K : Body) (X Y : ι → Plane) : Prop :=
  ∀ i, X i ∈ Metric.closedBall (L i).start d ∧ X i ∈ interior K.pts ∧
    Y i ∈ Metric.closedBall (L i).stop d ∧ Y i ∈ interior K.pts

theorem product_approximation (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (L : ι → Beam N) (ho : ∀ i, (L i).Ordinary) :
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ ∀ W : ι → Slab, Narrow L ρ W →
      ∀ a b : ℝ, 0 < a → 0 ≤ b → ∀ k : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ X Y : ι → Plane, Inside L d K X Y → ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ P : ι → ℝ, (∀ i, |P i| ∈ Icc a b) → ∀ T : ι → ℝ,
        ‖(∏ i, (L i).actual (W i) z (X i) (Y i) h (P i) (T i)) - paths L W z X Y h P T‖ ≤
          C*h^k := by
  choose ρ d hρ hd he using fun i => approximation h₅ G (ho i)
  obtain ⟨r,hr,hr'⟩ := common_scale ρ hρ
  obtain ⟨s,hs,hs'⟩ := common_scale d hd
  refine ⟨r,s,hr,hs,fun W hw a b ha hb k => ?_⟩
  choose R hR hres using fun i => he i (W i)
    ((sub_le_sub_left (hr' i) _).trans_lt (hw i).1)
    ((hw i).2.trans_le (add_le_add_right (hr' i) _)) a ha (k+Fintype.card ι)
  choose A hA hact using fun i => (L i).actual_bound (W i) hb
  choose B hB hmod using fun i => (L i).model_bound (W i) hb
  obtain ⟨C,hC,hc⟩ := scaled_product A B R hA hB hR k
  have hj : ∀ᶠ z in 𝓝 (0:space N), ∀ i : ι, Tail.Fan.delta z (L i).edge < π/2 :=
    eventually_all.mpr (fun i => (delta_continuous (by omega) (L i).edge).tendsto.eventually
      (eventually_lt_nhds (obtuse_zero h₅ (L i).edge)))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_all.mpr hres,hj] with z hz hv
  intro K F X Y hxy h hh P hp T
  rw [paths_eq]
  apply hc h hh
  · exact fun i => hact i F (hv i).le _ _ h hh _ (hp i).2 _
  · exact fun i => hmod i _ _ _ h hh _ (hp i).2 _
  · intro i
    obtain ⟨hx,hx',hy,hy'⟩ := hxy i
    exact hz i F _ (Metric.closedBall_subset_closedBall (hs' i) hx) hx'
      _ (Metric.closedBall_subset_closedBall (hs' i) hy) hy' h hh.1 _ (hp i).1 _

end Beam

end Polygon.Transfer.NormalForm.Sectors
