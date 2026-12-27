import Polygon.PolygonFan
import Polygon.CornerRateAngular

/-! # Angular rigidity with an upper bound on the number of vertices

The scalar lower bound in the regularity argument follows here from
cardinality alone. There is no appeal to a third heat coefficient. -/
noncomputable section
namespace Polygon.CornerRate.Polytope
open scoped Function
open Set Real MeasureTheory Filter Topology Tangential Angles

variable {K R : Body} {n : ℕ}

lemma mass (N : NormalData K) (k : ℕ) : ∑ j, N.lengths k j / π = (2:ℝ) := by
  haveI := N.prob
  let A (j : Fin (N.count k)) := N.label k ⁻¹' {j}
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      hij ((show N.label k x = i from hx).symm.trans (show N.label k x = j from hy))
  have hU : (⋃ j, A j) = Set.univ := Set.eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨N.label k x,rfl⟩
  have he := measureReal_iUnion_fintype (μ := N.law) hd
    (fun i => N.measurable k (measurableSet_singleton i))
  rw [hU,probReal_univ] at he
  unfold A at he
  simp_rw [N.weights] at he
  rw [show (2:ℝ) = 1 * 2 from (one_mul _).symm,he,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma tangent_gap {d : ℝ} (hd : d < π) (c : ℝ) :
    ((d/π)*(1+c^2) - (c-1)^2)/24 ≤ (ratio d - 1/ratio d)/24 := by
  have hx := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr hd)
  have hs := div_nonneg (sq_nonneg (c*(1-d/π)-1)) hx.le
  rw [ratio,one_div,inv_inv]
  have key : (1-d/π)⁻¹ - (1-d/π) - ((d/π)*(1+c^2) - (c-1)^2) =
      (c*(1-d/π)-1)^2 / (1-d/π) := by
    rw [eq_div_iff hx.ne']
    generalize hdπ : d/π = z at *
    field_simp
    ring
  linarith only [key,hs]

lemma lower (hn : 3 ≤ n) (N : NormalData K) (h : ∀ k, N.count k ≤ n) :
    2*π*((target n+1)/12) ≤ N.B := by
  refine ge_of_tendsto N.bridge (Eventually.of_forall fun k => ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let c := target n
  refine le_trans ?_ (Finset.sum_le_sum fun j _ =>
    tangent_gap ((N.lengths_pos k j).2.trans_lt N.bound) c)
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,mass,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hc : ((n:ℝ)-2)*c = n := by
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_div_cancel₀ _ (by linarith : (n:ℝ)-2 ≠ 0)
  have he : (target n+1)/12 = (2*(1+c^2)-(n:ℝ)*(c-1)^2)/24 := by
    change (c+1)/12 = _
    linear_combination (c-1)/24 * hc
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h k) (sq_nonneg _)) _) (by norm_num)

theorem regular_of_count (hn : 3 ≤ n) (hR : Regular n R)
    (ha : area K = area R) (hp : perimeter K = perimeter R)
    (N : NormalData K) (h : ∀ k, N.count k ≤ n) : Congruent K R := by
  haveI := N.prob
  have hiso : perimeter K ^ 2 / (4 * area K) = (n:ℝ) * tan (π/n) := by
    rw [ha,hp,regular_ratio hn hR]
  obtain ⟨hx,hb,hw⟩ := limit_formulas N.measurable N.weights N.bound N.lengths_pos
    N.limit N.bridge N.disk
  obtain ⟨_,hv,_,heq⟩ := limit_rigidity (X := fun x => Angles.ratio (N.X x)) hn hx
    hb (lower hn N h) hw (area_pos K) N.mixed N.support hiso
  obtain ⟨hlen, _, hf, hcount⟩ := regular_gaps
    (E := fun i => Set.Ioo (N.a i) (N.a i + N.δ i)) hn N.positive
    (fun _ => measurableSet_Ioo) N.disjoint N.measure
    (fun i => by
      filter_upwards [N.gap_val i] with x h hx'
      exact congrArg Angles.ratio (h hx'))
    (by
      filter_upwards [N.outside] with x h hx'
      simp [Angles.ratio, h hx']) heq
  have heq' := N.equalCase hv
  rw [support_of_equal_gaps (by omega : 0 < n) hf hcount hlen N.left N.right N.disjoint N.arcs] at heq'
  exact Tangential.rigidity hn hR (area_pos R) ha heq'

end Polygon.CornerRate.Polytope
