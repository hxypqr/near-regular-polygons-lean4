import Polygon.OrbitWordParamConeSlotMixedCost

/-! # Simultaneous error bound for a prescribed subset of the reflected slots -/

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

variable (L : ι → Beam N) (A : Finset ι)


def MixedPrepared (ρ d : ℝ) : Prop :=
  ∀ W : ι → Slab, Narrow L ρ W →
      ∀ a b : ℝ, 0 < a → 0 ≤ b → ∀ k : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ X Y : ι → Plane, Inside L d K X Y → ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ P : ι → ℝ, (∀ i, |P i| ∈ Icc a b) → ∀ T : ι → ℝ,
        ‖(∏ i, (L i).actual (W i) z (X i) (Y i) h (P i) (T i)) - mixedPaths L A W z X Y h P T‖ ≤
          C*h^k

theorem prepare_mixed (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (L : ι → Beam N) (A : Finset ι) (ho : ∀ i ∈ A, (L i).Ordinary) :
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ MixedPrepared L A ρ d := by
  choose ρ d hρ hd he using fun i : A => approximation h₅ G (ho i i.2)
  obtain ⟨r,hr,hr'⟩ := common_scale ρ hρ
  obtain ⟨s,hs,hs'⟩ := common_scale d hd
  refine ⟨r,s,hr,hs,fun W hw a b ha hb k => ?_⟩
  choose R hR hres using fun i => he i (W i)
    ((sub_le_sub_left (hr' i) _).trans_lt (hw i).1)
    ((hw i).2.trans_le (add_le_add_right (hr' i) _)) a ha (k+Fintype.card ι)
  choose U hA hact using fun i => (L i).actual_bound (W i) hb
  choose B hB hmod using fun i => (L i).model_bound (W i) hb
  let E : ι → ℝ := fun i => if hj : i ∈ A then R ⟨i,hj⟩ else 0
  have hE (i : ι) : 0 ≤ E i := by unfold E; split; exact hR _; exact le_rfl
  obtain ⟨C,hC,hc⟩ := scaled_product U (fun i => max (U i) (B i)) E hA
    (fun i => (hA i).trans (le_max_left _ _)) hE k
  have hj : ∀ᶠ z in 𝓝 (0:space N), ∀ i : ι, Tail.Fan.delta z (L i).edge < π/2 :=
    eventually_all.mpr (fun i => (delta_continuous (by omega) (L i).edge).tendsto.eventually
      (eventually_lt_nhds (obtuse_zero h₅ (L i).edge)))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_all.mpr hres,hj] with z hz hv
  intro K F X Y hxy h hh P hp T
  rw [mixed_eq]
  apply hc h hh
  · exact fun i => hact i F (hv i).le _ _ h hh _ (hp i).2 _
  · intro i
    unfold combined
    split
    · exact (hmod i _ _ _ h hh _ (hp i).2 _).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hh.1.le)
    exact (hact i F (hv i).le _ _ h hh _ (hp i).2 _).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hh.1.le)
  · intro i
    obtain ⟨hx,hx',hy,hy'⟩ := hxy i
    by_cases hi : i ∈ A
    · simp only [combined,if_pos hi,E,dif_pos hi]
      exact hz ⟨i,hi⟩ F _ (Metric.closedBall_subset_closedBall (hs' ⟨i,hi⟩) hx) hx'
        _ (Metric.closedBall_subset_closedBall (hs' ⟨i,hi⟩) hy) hy' h hh.1 _ (hp i).1 _
    simp [combined,hi,E]

lemma MixedPrepared.shrink {L : ι → Beam N} {A : Finset ι} {ρ d r s : ℝ}
    (hp : MixedPrepared L A ρ d) (hr : r ≤ ρ) (hs : s ≤ d) : MixedPrepared L A r s := by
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
