import Polygon.SharpTruncateWeighted
import Polygon.SharpTruncateKernel
import Polygon.SharpHeat

/-! # Heat trace power law from simultaneous mode estimates -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace


variable {P : Body} {c : Plane} {ν : ℝ} (D : Basis P P P)

private lemma thermal_term {x y t h A B : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (ht : 0 < t) (ha : 0 < A) (hh : 0 < h)
    (hs : x⁻¹ - y⁻¹ ≤ A * (1+x)^2 * exp (2*(t/8)*x) * h^(2*ν))
    (hp : (1+x)^4 ≤ B * exp ((t/4)*x)) :
    exp (-t*x) - exp (-t*y) ≤
      (2*(1+t)*A*B*h^(2*ν)) * exp (-(t/2)*x) := by
  apply (weight_shift hx hy ht).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 2*(1+t)*(1+x)^2)) (exp_pos _).le).trans ?_
  let a := exp (-t*x) * (2*(1+t)*A*exp (2*(t/8)*x)*h^(2*ν))
  have hpos : 0 ≤ a := by unfold a; positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hp hpos).trans_eq ?_)
  · unfold a
    ring
  unfold a
  rw [show -(t/2)*x = -t*x + 2*(t/8)*x + (t/4)*x by ring,exp_add,exp_add]
  ring

theorem heat_single (hd : UniformDecay D c ν) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Body, Cut P K c h →
      |heat P t - heat K t| ≤ A*h^(2*ν) := by
  obtain ⟨A,hA,ha⟩ := uniform_inverse D hd (show 0 < t/8 by positivity)
  obtain ⟨B,hB,hb⟩ := exp_dom 4 (show 0 < t/4 by positivity)
  have hsum := heat_summable P (half_pos ht)
  have hp : 0 < heat P (t/2) :=
    (exp_pos _).trans_le (hsum.le_tsum 0 (fun _ _ => (exp_pos _).le))
  refine ⟨2*(1+t)*A*B*heat P (t/2), by positivity, ?_⟩
  filter_upwards [ha,self_mem_nhdsWithin] with h hm hh K hK
  change 0 < h at hh
  have ho (j) := eigen_mono hK.1 j (Trials.exists_admissible _ _)
  have he : heat K t ≤ heat P t := by
    refine (heat_summable K ht).tsum_le_tsum (fun j => ?_) (heat_summable P ht)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (ho j) (neg_nonpos.mpr ht.le))
  rw [abs_of_nonneg (sub_nonneg.mpr he), heat, heat, ← (heat_summable P ht).tsum_sub
    (heat_summable K ht)]
  refine (((heat_summable P ht).sub (heat_summable K ht)).tsum_le_tsum
    (fun j => thermal_term (eigen_pos P j) (ho j) ht hA hh (hm K hK j)
      (hb _ (eigen_pos P j).le))
    (hsum.mul_left (2*(1+t)*A*B*h^(2*ν)))).trans_eq ?_
  rw [tsum_mul_left,heat]
  ring

theorem heat_bound (hd : UniformDecay D c ν)
    {ι : Type} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Body, Cut P K c h →
      heatError t P K ≤ A*h^(2*ν) := by
  choose b hb hh using fun i => heat_single D hd (ht i)
  have hn : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => (hb i).le
  refine ⟨(∑ i, b i)+1, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hh, self_mem_nhdsWithin] with s hs hp K hK
  change 0 < s at hp
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((∑ i, b i)+1)*s^(2*ν))).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (hs i K hK).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f:=b) (fun k _ => (hb k).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity))

end Polygon.Sharp.Truncate
