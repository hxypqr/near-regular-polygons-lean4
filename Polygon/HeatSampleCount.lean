import Polygon.HeatSampleGlobal
import Polygon.HeatLocatePhysical

/-! # Fixed numbers of short-time observations for arbitrary convex competitors -/
noncomputable section
namespace Polygon
open Set MeasureTheory Filter Topology OrbitFactor CornerRate
variable {n m : ℕ} {R : Body} {b : ℝ}

theorem GlobalConvexHeat.finite {t : Fin m → ℝ} {α : ℝ}
    (h : GlobalConvexHeat n R t α) (ha : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∀ P K : Body, NGon n P → gap P R < r →
      (∀ i, heat P (t i) = heat K (t i)) → Congruent P K := by
  obtain ⟨r,C,hr,_,h⟩ := h
  refine ⟨r,hr,fun P K hp hx he => ?_⟩
  have hz : heatError t P K = 0 := norm_eq_zero.mpr (funext fun i => sub_eq_zero.mpr (he i))
  have hu := h P K hp hx 0 le_rfl hr.le hz.le
  rw [Real.zero_rpow ha.ne',mul_zero] at hu
  exact gap_zero_iff.mp (le_antisymm hu (gap_nonneg _ _))

theorem HeatExperiment.finite (hn : 3 ≤ n) (h : HeatExperiment n R m b) :
    ∃ (t : Fin m → ℝ) (r : ℝ), Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
      0 < r ∧ ∀ P K : Body, NGon n P → gap P R < r →
      (∀ i, heat P (t i) = heat K (t i)) → Congruent P K := by
  obtain ⟨t,hi,ht,hg⟩ := h
  obtain ⟨α,ha⟩ := HeatSample.admissible_exponent hn
  obtain ⟨r,hr,hf⟩ := (hg α ha).finite ha.1
  exact ⟨t,r,hi,ht,hr,hf⟩

namespace HeatSample

theorem positive_tuple {d : ℕ} {P : (Fin d → ℝ) → Prop} (hb : 0 < b)
    (hp : ∀ᵐ t ∂volume, P t) :
    ∃ t, (∀ i, t i ∈ Ioo 0 b) ∧ P t := by
  let U := {t : Fin d → ℝ | ∀ i, t i ∈ Ioo 0 b}
  have ho : IsOpen U := by
    unfold U
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have hu : U.Nonempty := ⟨fun _ => b/2,fun _ => ⟨half_pos hb,half_lt_self hb⟩⟩
  exact Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos volume hu).ne' (ae_restrict_of_ae hp)

theorem full_count [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow (Dihedral.invariants hn)) n) :
    HeatExperiment n R (4*n) b := by
  obtain ⟨t,ht,hi,hd⟩ := positive_tuple hb ((ae_injective (4*n-7)).and
    (ae_secants hn (Dihedral.invariants hn) (fun _ h => time_analytic hn hR _ h) gen.span))
  have hx := ThreeLimit.experiment (three_limit hn hR) hn hR hb hi ht (hd fun i => (ht i).1)
  rwa [show 4*n-7+7 = 4*n by omega] at hx

end HeatSample

/-- The only remaining input is the polygonal rank condition. -/
theorem rank_heat_convex [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (h : RankInput hn hR) : HeatExperiment n R (4*n) b :=
  HeatSample.full_count hn hR hb
    (h.generation (Tail.marked_estimates hn hR).expansion Sector.classical_polygon
      (Tail.marked_contours hn hR))

/-- A basis of three rows saves two observations compared with the secant count. -/
theorem triangle_heat_ten (hR : Regular 3 R) (hb : 0 < b) : HeatExperiment 3 R 10 b := by
  obtain ⟨t,hi,ht,hd⟩ := HeatSample.basis_detects (by decide : 3 ≤ 3) hR
    (Dihedral.invariants (by decide)) (triangle_generation hR Sector.classical_polygon)
    (selected_triangle_dimension _) le_rfl hb
  exact HeatSample.ThreeLimit.experiment (HeatSample.three_limit (by decide) hR) (by decide) hR hb hi ht hd

/-- The seven quadrilateral rows and the same four plus three earlier times. -/
theorem square_heat_fourteen (hR : Regular 4 R) (hb : 0 < b) : HeatExperiment 4 R 14 b := by
  obtain ⟨t,hi,ht,hd⟩ := HeatSample.basis_detects (by decide : 3 ≤ 4) hR
    (Dihedral.invariants (by decide)) (square_generation hR)
    (selected_square_dimension _) le_rfl hb
  exact HeatSample.ThreeLimit.experiment (HeatSample.three_limit (by decide) hR) (by decide) hR hb hi ht hd

end Polygon
