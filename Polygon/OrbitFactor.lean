import Polygon.OrbitFactorCompanion
import Polygon.OrbitFactorSeries

/-! # Analytic factorization for a finite group

Given any polynomial generating list for the invariants, every analytic
invariant germ factors through that list. We use finite matrices for
scaled multiplication by each coordinate and substitute them into the
Taylor series on the original space. The scaling puts their values at
the origin inside its convergence ball. Taking an orbit sum of the
evaluation vectors recovers the invariant germ.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Module Finset OrbitMetric
open scoped NNReal ENNReal

variable {V G ι I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {p : ι → V → ℝ} {ρ : G →* (V →ₗ[ℝ] V)}

omit [DecidableEq I] in
theorem moment_poly (ρ : G →* (V →ₗ[ℝ] V)) (L : I → Dual ℝ V) (a : Box G I) :
    transfer ρ (fun x => vector L x a) ∈ polys V := by
  have h : (∑ g : G, ∏ i, (⇑((L i).comp (ρ g)) : V → ℝ)^(a i).val) ∈ polys V :=
    (polys V).sum_mem fun g _ => (polys V).prod_mem fun i _ =>
      (polys V).pow_mem (Algebra.subset_adjoin (Set.mem_range_self ((L i).comp (ρ g)))) _
  convert h using 1
  ext x
  simp only [transfer_apply,vector,Finset.sum_apply,Finset.prod_apply,Pi.pow_apply]
  rfl

theorem moment_lift (hp : Generates ρ p) (L : I → Dual ℝ V) :
    ∃ m : (ι → ℝ) → State G I, AnalyticAt ℝ m 0 ∧
      ∀ x, m (coords p x) = ∑ g : G, vector L (ρ g x) := by
  choose Q hQ eqQ using fun a =>
    poly_factor (hp.2 _ (moment_poly ρ L a) (transfer_inv ρ _))
  refine ⟨fun y a => Q a y,AnalyticAt.pi hQ,fun x => ?_⟩
  ext a
  rw [Finset.sum_apply]
  exact eqQ a x

theorem finite_matrices (hp : Generates ρ p) (b : OrthonormalBasis I ℝ V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : (ι → ℝ) → I → Op (State G I)) (L : I → Dual ℝ V),
      AnalyticAt ℝ T 0 ∧ ‖T 0‖ ≤ ε ∧
      ∀ x i, T (coords p x) i (vector L x) = b.toBasis.coord i x • vector L x := by
  let L := fun i => ε⁻¹ • b.toBasis.coord i
  choose c hc hz he using fun i => lift_characteristic hp (L i)
  refine ⟨fun y => ε • companion c y,L,(companion_analytic hc).const_smul (c:=ε),?_,?_⟩
  · dsimp only
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le (companion_bound hz)
  · intro x i
    change ε • companion c (coords p x) i (vector L x) = _
    rw [companion_eigen L (fun i => he i x)]
    simp only [L,LinearMap.smul_apply,smul_eq_mul,smul_smul,← mul_assoc,
      mul_inv_cancel₀ hε.ne',one_mul]

variable [FiniteDimensional ℝ V]

set_option maxHeartbeats 1200000 in
theorem factor_basis (hp : Generates ρ p) (hi : ∀ i g x, p i (ρ g x) = p i x)
    (b : OrthonormalBasis I ℝ V) {f : V → ℝ} (hf : AnalyticAt ℝ f 0)
    (hinv : ∀ g, ∀ᶠ x in 𝓝 (0:V), f (ρ g x) = f x) :
    ∃ F : (ι → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧ ∀ᶠ x in 𝓝 (0:V), f x = F (coords p x) := by
  obtain ⟨P,r,hP⟩ := hf
  let B := lift b (Op (State G I)) P
  have hB : 0 < B.radius := lift_radius b _ hP.radius_pos
  have hne : Metric.eball (0:I → Op (State G I)) B.radius ∈ 𝓝 0 := Metric.eball_mem_nhds _ hB
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hne
  obtain ⟨ε,hε,hεδ⟩ := exists_between hδ
  obtain ⟨T,L,hT,hT₀,hTe⟩ := finite_matrices hp b ε hε
  have hTmem : T 0 ∈ Metric.eball 0 B.radius := hδ' (by
    rw [Metric.mem_ball,dist_zero_right]
    exact hT₀.trans_lt hεδ)
  obtain ⟨m,hm,hm'⟩ := moment_lift hp L
  let F := fun y => (B.sum (T y) (m y)) 0 / Fintype.card G
  refine ⟨F,?_,?_⟩
  · have hA : AnalyticAt ℝ (fun y => B.sum (T y)) 0 :=
      ((B.hasFPowerSeriesOnBall hB).analyticAt_of_mem hTmem).comp hT
    have hEval : AnalyticAt ℝ (fun y => B.sum (T y) (m y)) 0 :=
      ((ContinuousLinearMap.apply ℝ (State G I)).analyticAt_bilinear _).comp₂ hm hA
    let l : State G I →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    exact ((l.analyticAt _).comp hEval).div analyticAt_const (by positivity)
  have ht : ∀ᶠ x in 𝓝 (0:V), T (coords p x) ∈ Metric.eball 0 B.radius := by
    have hu := (coords_continuous hp.1).tendsto 0
    rw [coords_zero] at hu
    exact (hT.continuousAt.tendsto.comp hu).eventually
      (Metric.isOpen_eball.mem_nhds hTmem)
  have hx : ∀ᶠ x in 𝓝 (0:V), ∀ g : G, ρ g x ∈ Metric.eball 0 r := by
    apply eventually_all.mpr
    intro g
    have hu := (ρ g).continuous_of_finiteDimensional.tendsto 0
    rw [map_zero] at hu
    exact hu.eventually (Metric.eball_mem_nhds _ hP.r_pos)
  filter_upwards [ht,hx,eventually_all.mpr hinv] with x ht' hx' hi'
  have he (g : G) :
      B.sum (T (coords p x)) (vector L (ρ g x)) = f x • vector L (ρ g x) := by
    have hc : coords p (ρ g x) = coords p x := by ext i; simp only [coords,hi]
    rw [← hi' g]
    exact sum_eigen b hP (fun i => by rw [← hc];exact hTe _ i) (hx' g) ht'
  have hzero (g : G) : vector L (ρ g x) (0 : Box G I) = 1 := by simp [vector]
  unfold F
  rw [hm',map_sum]
  simp only [Finset.sum_apply,he,Pi.smul_apply,hzero,smul_eq_mul,mul_one,
    sum_const,card_univ,nsmul_eq_mul]
  field_simp

/-- The real analytic quotient theorem for an arbitrary finite linear
group in finite dimensions. The generators need not be independent. -/
theorem factor (hp : Generates ρ p) (hi : ∀ i g x, p i (ρ g x) = p i x)
    {f : V → ℝ} (hf : AnalyticAt ℝ f 0)
    (hinv : ∀ g, ∀ᶠ x in 𝓝 (0:V), f (ρ g x) = f x) :
    ∃ F : (ι → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧ ∀ᶠ x in 𝓝 (0:V), f x = F (coords p x) :=
  factor_basis hp hi (stdOrthonormalBasis ℝ V) hf hinv

end OrbitFactor
end Polygon
