import Polygon.OrbitFactorArcs
import Polygon.Generation

/-! # The short-time expansion in the actual invariant coordinates

Every linear image of the marked heat row has a three-term asymptotic
expansion. The coefficients are the three explicit weighted sums of
derivatives along the same short straight segments. -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Low
open Real Set Filter Topology Module Finset OrbitMark ShapeRate CornerRate Erosion

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {ι Ξ : Type} [Fintype ι] [MeasurableSpace Ξ] {L : Law Ξ} {a C : ℝ}

def Computes (A : Invariants n ι) (D : Directions ↥(space n) ι n) : Prop :=
  ∀ P, A.projection.project (jet n P) = D.row P

variable (D : Directions ↥(space n) ι n)

def geom (F : Fin D.count → ℝ → ℝ) : Row ι :=
  ∑ i, Wave.coeff (F i) (D.order i) • D.weight i

def areaRow (hn : 3 ≤ n) (hR : Regular n R) :=
  geom D fun i => area ∘ path hn hR (D.dir i)

def lengthRow (hn : 3 ≤ n) (hR : Regular n R) :=
  geom D fun i => perimeter ∘ path hn hR (D.dir i)

def angleRow (T : ∀ i, Straight L hn hR (D.dir i) a C) :=
  geom D fun i => (T i).sides.model.constant

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option maxHeartbeats 1200000 in
theorem expansion (A : Invariants n ι) (hD : Computes A D)
    (S : MarkedSeries hn hR) (hf : S.FullExpansion)
    (B : Motion L) (ha : 0 < a) (ha' : 0.30 < a^2)
    (T : ∀ i, Straight L hn hR (D.dir i) a C) (e : Row ι →ₗ[ℝ] U) :
    JetSpan.Expansion (e ∘ S.fullRow A) (e (areaRow D hn hR))
      ((-√π/2) • e (lengthRow D hn hR)) ((4*π) • e (angleRow D T)) 0.30 := by
  obtain ⟨d,hd,hd'⟩ := exists_between ha'
  have harc (i) := (T i).sides.model.arc ha (B.upper_bound ha) B.bounded
    (by linarith : 0 < d) hd' (T i).derivatives
  have hreg (i) := (T i).regular _ (D.bound i)
  have iden := eventually_all.mpr fun i => ShapeRate.row (T i).sides.model (D.order i)
    (hreg i).1 (hreg i).2.1 (hreg i).2.2 (harc i)
  let rem := fun i t => Wave.coeff
    (fun s => 4*π*t*(T i).sides.model.residual t s) (D.order i)
  have hl : Tendsto (fun t => ∑ i, (rem i t / damp 0.30 t) • e (D.weight i))
      (𝓝[>] (0:ℝ)) (𝓝 (∑ _i : Fin D.count, (0:U))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [zero_smul] using ((harc i).normalize.rate hd (D.order i)).smul_const
      (e (D.weight i))
  rw [sum_const_zero] at hl
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hl.norm.eventually (gt_mem_nhds (by simp : ‖(0:U)‖ < 1)),
    iden,self_mem_nhdsWithin] with t ht hi (ht' : 0 < t)
  have he : S.fullRow A t = geom D (fun i s => Polygon.U (path hn hR (D.dir i) s) t) := by
    change A.projection.project (jet n (S.fullSeries t)) = _
    rw [hD]
    unfold Directions.row geom
    exact sum_congr rfl fun i _ => by rw [← line_coeff (hf t ht') (D.order i) (D.dir i)]; rfl
  have hres : e (S.fullRow A t) -
      (e (areaRow D hn hR) + √t • (-√π/2) • e (lengthRow D hn hR)
        + t • (4*π) • e (angleRow D T)) = ∑ i, rem i t • e (D.weight i) := by
    rw [he]
    simp only [areaRow,lengthRow,angleRow,geom,map_sum,map_smul,smul_sum,
      ← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hi i]
    unfold rem
    module
  change ‖e (S.fullRow A t) - _‖ ≤ 1 * ‖damp 0.30 t‖
  rw [hres,one_mul,Real.norm_of_nonneg (damp_pos _ _).le]
  change ‖∑ i, (rem i t / damp 0.30 t) • e (D.weight i)‖ < 1 at ht
  simp only [div_eq_inv_mul,mul_smul,← smul_sum,norm_smul,norm_inv,
    Real.norm_of_nonneg (damp_pos _ _).le] at ht
  exact ((inv_mul_lt_iff₀ (damp_pos _ _)).mp ht).le.trans_eq (mul_one _)

end OrbitFactor.Low
end Polygon
