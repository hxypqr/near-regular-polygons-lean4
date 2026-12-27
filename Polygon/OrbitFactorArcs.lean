import Polygon.OrbitFactorHeat

/-! # Extract the normalized heat row along fixed straight marked arcs

The common set of directions used to evaluate a jet is independent of
time. Each can be shortened by any positive factor, at the cost of the
inverse power in its weight. This gives precisely the normalization used
in the heat-arc realization.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Module Finset OrbitMark MeasureTheory

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

theorem line_coeff {f : V → ℝ} {P : FormalMultilinearSeries ℝ V ℝ}
    (h : HasFPowerSeriesAt f P 0) (k : ℕ) (v : V) :
    Wave.coeff (fun s : ℝ => f (s • v)) k = P k (fun _ => v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have h' : HasFPowerSeriesAt f P (L 0) := by rw [map_zero];exact h
  have hu := h'.compContinuousLinearMap (u:=L) (x:=0)
  have he := congrArg (fun Q : FormalMultilinearSeries ℝ ℝ ℝ => Q.coeff k)
    (hu.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hu)
  change Wave.coeff (f ∘ L) k = _
  rw [Wave.coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    hu.analyticAt.contDiffAt (Set.left_mem_Icc.mpr zero_le_one)]
  simp only [FormalMultilinearSeries.coeff_ofScalars] at he
  rw [he]
  change P k (L ∘ (fun _ => (1:ℝ))) = _
  simp [L,Function.comp_def]

variable {n : ℕ}

def Directions.shorter (D : Directions V ι n) (r : ℝ) : Directions V ι n where
  count := D.count
  dir i := r • D.dir i
  order := D.order
  weight i := (r^(D.order i))⁻¹ • D.weight i
  bound := D.bound

theorem Directions.row_shorter (D : Directions V ι n) {r : ℝ} (hr : 0 < r)
    (P : FormalMultilinearSeries ℝ V ℝ) :
    (D.shorter r).row P = D.row P := by
  change (∑ i : Fin D.count, P (D.order i) (fun _ => r • D.dir i) •
      (r^(D.order i))⁻¹ • D.weight i) = D.row P
  unfold row
  refine sum_congr rfl (fun i _ => ?_)
  rw [(P (D.order i)).map_smul_univ (fun _ => r) (fun _ => D.dir i),
    prod_const,card_univ,Fintype.card_fin,smul_eq_mul,smul_smul,
    mul_comm (r^_),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),mul_one]

variable [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

def path (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (s : ℝ) :=
  body hn hR (s • x)

namespace MarkedSeries
variable (S : MarkedSeries hn hR) (A : Invariants n ι)

def FullExpansion : Prop :=
  ∀ t, 0 < t → HasFPowerSeriesAt (fun x => U (body hn hR x) t) (S.fullSeries t) 0

set_option maxHeartbeats 800000 in
theorem extract (hf : S.FullExpansion)
    (D : Directions ↥(space n) ι n) (hd : ∀ t, S.fullRow A t = D.row (S.fullSeries t))
    (t : ℝ) (ht : 0 < t) (v : ι → ℝ) :
    S.fullRow A t v =
      ∑ i, D.weight i v * Wave.coeff (fun s => U (path hn hR (D.dir i) s) t) (D.order i) := by
  rw [hd,Directions.row,_root_.sum_apply]
  apply sum_congr rfl
  intro i _
  have he := line_coeff (hf t ht) (D.order i) (D.dir i)
  change Wave.coeff (fun s => U (path hn hR (D.dir i) s) t) (D.order i) =
    S.fullSeries t (D.order i) (fun _ => D.dir i) at he
  rw [he,smul_apply,smul_eq_mul]
  exact mul_comm _ _

theorem small_directions (q : space n → Prop) (hq : ∀ᶠ x in 𝓝 (0:space n), q x) :
    ∃ D : Directions ↥(space n) ι n,
      (∀ i, q (D.dir i)) ∧
      (∀ t, S.fullRow A t = D.row (S.fullSeries t)) := by
  obtain ⟨D,_,hd⟩ := S.finite_directions A
  have hlim (i : Fin D.count) :
      Tendsto (fun r : ℝ => r • D.dir i) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun r : ℝ => r • D.dir i) by fun_prop).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hpos.and (eventually_all.mpr fun i => (hlim i).eventually hq)).exists
  exact ⟨D.shorter r,hr',fun t => (hd t).trans (D.row_shorter hr _).symm⟩

end MarkedSeries

open ShapeRate CornerRate Erosion Set

variable {Ξ : Type} [MeasurableSpace Ξ]

/-- Only the geometric model and its regularity along short segments
are requested. The heat row and the extraction weights are derived. -/
structure Straight (L : Law Ξ) (hn : 3 ≤ n) (hR : Regular n R) (x : space n)
    (a C : ℝ) where
  sides : Sides L (path hn hR x) n a C
  regular : ∀ k ≤ n, regularCoeff k (area ∘ path hn hR x) ∧
    regularCoeff k (perimeter ∘ path hn hR x) ∧ regularCoeff k sides.model.constant
  derivatives : ∀ j : ℕ, ∃ (p : ℕ) (B : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    ContDiffOn ℝ ((j:WithTop ℕ∞)+1) (sides.model.residual t) (Icc 0 1) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (j+1) (sides.model.residual t)
      (Icc 0 1) s‖ ≤ B*(t⁻¹)^p

theorem MarkedSeries.arcs (S : MarkedSeries hn hR) (A : Invariants n ι)
    (hf : S.FullExpansion) {L : Law Ξ} {a C : ℝ} (ha : 0 < a) (ha' : 0.30 < a^2)
    (hs : ∀ᶠ x in 𝓝 (0 : space n), Nonempty (Straight L hn hR x a C)) :
    Nonempty (HeatArcs L n ι (S.fullRow A)) := by
  obtain ⟨D,hD,hd⟩ := S.small_directions A _ hs
  let T := fun i => Classical.choice (hD i)
  refine ⟨⟨D.count,a,C,ha,ha',fun i => path hn hR (D.dir i),D.order,D.weight,
    fun i => (T i).sides,fun i => (T i).regular _ (D.bound i),
    fun i => (T i).derivatives,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact S.extract A hf D hd t ht

end OrbitFactor
end Polygon
