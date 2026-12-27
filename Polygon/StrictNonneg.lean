import Polygon.StrictRellich

/-! A nonnegative minimizer. Smooth approximations to the absolute
value preserve support and do not increase Dirichlet energy. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal

def smoothAbs (a t : ℝ) := Real.sqrt (t^2+a^2) - a

variable {a : ℝ} {u : Plane → ℝ} {K : Body}

lemma smoothAbs_nonneg (a t : ℝ) : 0 ≤ smoothAbs a t :=
  sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

lemma smoothAbs_bound (ha : 0 < a) (t : ℝ) : smoothAbs a t ≤ |t| := by
  unfold smoothAbs
  rw [sub_le_iff_le_add, Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [mul_nonneg ha.le (abs_nonneg t),sq_abs t]⟩

lemma smoothAbs_zero (ha : 0 < a) : smoothAbs a 0 = 0 := by
  simp [smoothAbs,Real.sqrt_sq ha.le]

lemma smoothAbs_limit (t : ℝ) :
    Tendsto (fun n => smoothAbs (step n) t) atTop (𝓝 |t|) := by
  have ht := (((step_lim.pow 2).const_add (t^2)).sqrt.sub step_lim)
  rw [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero] at ht
  exact ht

lemma smoothAbs_mass (hu : Trials.Smooth u) :
    Tendsto (fun n => Trials.mass (smoothAbs (step n) ∘ u)) atTop (𝓝 (Trials.mass u)) := by
  unfold Trials.mass
  apply tendsto_integral_of_dominated_convergence (fun x => (u x)^2)
  · intro n
    exact ((hu.cd.continuous.pow 2 |>.add (continuous_const (y:=(step n)^2))).sqrt.sub (continuous_const (y:=step n))
      |>.pow 2).aestronglyMeasurable
  · exact hu.mass_int
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (u x)]
    exact pow_le_pow_left₀ (smoothAbs_nonneg _ _) (smoothAbs_bound (step_pos n) _) 2
  · filter_upwards with x
    simpa only [sq_abs,Function.comp_apply] using (smoothAbs_limit (u x)).pow 2

lemma smoothAbs_smooth (ha : 0 < a) (hu : Trials.Smooth u) :
    Trials.Smooth (smoothAbs a ∘ u) := by
  refine ⟨?_,hu.cp.comp_left (smoothAbs_zero ha)⟩
  have hc : ContDiff ℝ ∞ (fun x => (u x)^2+a^2) := (hu.cd.pow 2).add contDiff_const
  exact (hc.sqrt (fun x => by positivity)).sub (contDiff_const (c:=a))

lemma smoothAbs_deriv (ha : 0 < a) (t : ℝ) :
    HasDerivAt (smoothAbs a) (t / Real.sqrt (t^2+a^2)) t := by
  have h := ((((hasDerivAt_id' t).pow 2).add_const (a^2)).sqrt
    (show t^2 + a^2 ≠ 0 by positivity)).sub_const a
  convert! h using 1
  all_goals first | rfl | (simp only [Pi.pow_apply]; ring)

lemma smoothAbs_energy (ha : 0 < a) (hu : Trials.Smooth u) :
    Trials.energy (smoothAbs a ∘ u) ≤ Trials.energy u := by
  apply integral_mono (smoothAbs_smooth ha hu).energy_int hu.energy_int
  intro x
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hd := (smoothAbs_deriv ha (u x)).comp_hasFDerivAt x
    (hu.cd.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [div_le_one (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma positive_tests (K : Body) :
    ∃ z : ℕ → Pair, (∀ i, z i ∈ tests K) ∧ (∀ i, ∀ᵐ x ∂volume, 0 ≤ (z i).1 x) ∧
      (∀ i, 1 - step i ≤ ‖(z i).1‖^2) ∧ (∀ i, ‖(z i).1‖^2 ≤ 1) ∧
      (∀ i, ‖(z i).2‖^2 ≤ eigen K 0 + step i) := by
  obtain ⟨z,hz,hunit,he,_⟩ := minimizing_seq K
  have h (i : ℕ) : ∃ w ∈ tests K, (∀ᵐ x ∂volume, 0 ≤ w.1 x) ∧
      1 - step i ≤ ‖w.1‖^2 ∧ ‖w.1‖^2 ≤ 1 ∧ ‖w.2‖^2 ≤ eigen K 0 + step i := by
    obtain ⟨u,hu,hs,hpair⟩ := hz i
    have hm : Trials.mass u = 1 := by rw [← pair_mass hu,hpair,hunit,one_pow]
    have ht := smoothAbs_mass hu
    rw [hm] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self _ (step_pos i)))).exists
    let v := smoothAbs (step n) ∘ u
    have hv : Trials.Smooth v := smoothAbs_smooth (step_pos n) hu
    have hs' : tsupport v ⊆ interior K.pts :=
      (tsupport_comp_subset (smoothAbs_zero (step_pos n)) u).trans hs
    refine ⟨pair hv,⟨_,hv,hs',rfl⟩,?_,?_,?_,?_⟩
    · filter_upwards [(scalar_mem hv).coeFn_toLp] with x hx
      change 0 ≤ (scalar_mem hv).toLp v x
      rw [hx]
      exact smoothAbs_nonneg _ _
    · rw [pair_mass]
      exact hn.le
    · rw [pair_mass,← hm]
      apply integral_mono hv.mass_int hu.mass_int
      intro x
      change v x ^ 2 ≤ u x ^ 2
      rw [← sq_abs (u x)]
      exact pow_le_pow_left₀ (smoothAbs_nonneg _ _) (smoothAbs_bound (step_pos n) _) 2
    · rw [pair_energy]
      apply (smoothAbs_energy (step_pos n) hu).trans
      rw [← pair_energy hu,hpair]
      exact he i
  choose w hw hp hl hu hE using h
  exact ⟨w,hw,hp,hl,hu,hE⟩

theorem nonnegative_minimizer (K : Body) :
    ∃ z ∈ H0 K, ‖z.1‖ = 1 ∧ ‖z.2‖^2 = eigen K 0 ∧ (∀ᵐ x ∂volume, 0 ≤ z.1 x) := by
  obtain ⟨z,hz,hp,hl,hu,he⟩ := positive_tests K
  let C := eigen K 0 + 2
  have hne := eigen_nonneg K 0
  have h₁ (i) : ‖(z i).1‖ ≤ C := by unfold C; nlinarith [hu i]
  have h₂ (i) : ‖(z i).2‖ ≤ C := by
    have hstep : step i ≤ 1 := by
      unfold step
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    unfold C
    nlinarith [he i,sq_nonneg (‖(z i).2‖ - 1)]
  have ht : Tendsto (fun i => ‖(z i).1‖^2) atTop (𝓝 1) := by
    have hw : Tendsto (fun i => 1-step i) atTop (𝓝 1) := by
      simpa using step_lim.const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hw tendsto_const_nhds hl hu
  have ht' : Tendsto (fun i => ‖(z i).2‖^2) atTop (𝓝 (eigen K 0)) := by
    have hw := ht.const_mul (eigen K 0)
    rw [mul_one] at hw
    have hq := step_lim.const_add (eigen K 0)
    rw [add_zero] at hq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hw hq
      (fun i => lower ((tests K).le_topologicalClosure (hz i))) he
  obtain ⟨φ,u,hφ,hlim⟩ := rellich K z C hz h₁ h₂
  have hunit : ‖u‖ = 1 := by
    have hsq := tendsto_nhds_unique (hlim.norm.pow 2) (ht.comp hφ.tendsto_atTop)
    nlinarith [norm_nonneg u]
  have hf : ∀ i, z (φ i) ∈ H0 K := fun i => (tests K).le_topologicalClosure (hz (φ i))
  have hg := ht'.comp hφ.tendsto_atTop
  obtain ⟨v,htv⟩ := cauchySeq_tendsto_of_complete
    (gradient_cauchy (z:=fun i => z (φ i)) hf hunit hlim hg)
  have hconv : Tendsto (fun i => z (φ i)) atTop (𝓝 (u,v)) := hlim.prodMk_nhds htv
  have hmem : (u,v) ∈ H0 K :=
    (tests K).isClosed_topologicalClosure.mem_of_tendsto hconv (Eventually.of_forall hf)
  refine ⟨(u,v),hmem,hunit,tendsto_nhds_unique (htv.norm.pow 2) hg,?_⟩
  obtain ⟨ψ,_,hψ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hψ,ae_all_iff.mpr hp] with x hx hx'
  exact ge_of_tendsto hx (Eventually.of_forall fun i => hx' _)

end Polygon.Strict
