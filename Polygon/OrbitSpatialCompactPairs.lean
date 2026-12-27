import Polygon.OrbitWordParamConeLineInterior

/-! # Uniform local estimates over compact families of weighted pairs -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab.Slice
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

def PairDecay (x : Plane) (r : ℝ) (U : Set Foci) :=
  ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
    Function.support f ⊆ closedBall x r →
    ∀ (T : ℝ) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ w ∈ U, ‖∫ y, integrand W V f T h w y‖ ≤ C*h^k

lemma good_ball {z : Foci} {v : Plane} (hg : Good v z) :
    ∃ d : ℝ, 0 < d ∧ PairDecay z.1 (d/2) (closedBall z d) := by
  have hv : v ≠ 0 := by
    intro he
    exact hg.2.2.2.2 (by rw [he,inner_zero_right])
  have hn := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : Good u z := by
    refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,?_⟩
    unfold u
    rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero hn.ne') hg.2.2.2.2
  apply interior_pass hu
  unfold u
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']

theorem compact_pairs (x : Plane) {K : Set Foci} (hk : IsCompact K)
    (hx : ∀ z ∈ K, z.1 = x) (hv : ∀ z ∈ K, ∃ v, Good v z) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : Set Foci, IsOpen U ∧ K ⊆ U ∧ PairDecay x r U := by
  classical
  choose d hd hh using fun i : K => good_ball (hv i i.property).choose_spec
  let B := fun i : K => ball i.val (d i)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover B (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hd ⟨z,hz⟩)⟩)
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i ∈ s, r < d i / 2 :=
    (eventually_all_finset s).mpr fun i _ => eventually_lt_nhds (half_pos (hd i))
  obtain ⟨r,hr,hl⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,hr,⋃ i ∈ s, B i,isOpen_biUnion (fun i _ => isOpen_ball),hs,?_⟩
  intro W V f hf hsf T k
  have ha (i : s) : Function.support f ⊆ closedBall (i.val: Foci).1 (d i.val/2) := by
    rw [hx i.val i.val.property]
    exact hsf.trans (closedBall_subset_closedBall (hl _ i.property).le)
  choose C hC hc using fun i : s => hh i.val W V f hf (ha i) T k
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun h hu w hw => ?_⟩
  obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hw
  have hb := hc ⟨i,hi⟩ h hu w (ball_subset_closedBall hw)
  exact hb.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=C) (fun j _ => hC j) (Finset.mem_univ (⟨i,hi⟩ : s)))
      (pow_nonneg hu.1.le _))

end Polygon.Transfer.NormalForm.Cone.Slab.Slice
