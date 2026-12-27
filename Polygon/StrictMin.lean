import Polygon.StrictRayleigh

/-! Construction of a weak minimizer from Rellich compactness. The
parallelogram identity upgrades scalar convergence to convergence
of the gradients along a minimizing sequence. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Module Filter
open scoped Topology

/-- Two standard PDE inputs. Compactness concerns bounded families of
test functions on one domain. Interior regularity concerns weak solutions
on one domain and is independent of minimization. -/
structure Inputs : Prop where
  compact : ∀ (K : Body) (z : ℕ → Pair) (C : ℝ), (∀ i, z i ∈ tests K) →
    (∀ i, ‖(z i).1‖ ≤ C) → (∀ i, ‖(z i).2‖ ≤ C) →
    ∃ (φ : ℕ → ℕ) (f : Scalar), StrictMono φ ∧ Tendsto (fun i => (z (φ i)).1) atTop (𝓝 f)
  regular : ∀ (K : Body) (z : Pair) (μ₀ : ℝ), z ∈ H0 K → Weak K z μ₀ →
    ∃ f : Plane → ℝ, AnalyticOnNhd ℝ f (interior K.pts) ∧
      ∀ᵐ x ∂volume, x ∈ interior K.pts → f x = z.1 x

variable {K : Body}

lemma normalized_test {b : ℝ} (hb : admissible K 0 b) :
    ∃ z ∈ tests K, ‖z.1‖ = 1 ∧ ‖z.2‖^2 ≤ b := by
  obtain ⟨V,hfin,hd,hV⟩ := hb
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hd]; omega)
  obtain ⟨u,hu⟩ := exists_ne (0:V)
  have hu' : (u : Plane → ℝ) ≠ 0 := fun h0 => hu (Subtype.ext h0)
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu'
  obtain ⟨hcd,hcp,hs,he⟩ := hV u u.property
  have hu₁ : Trials.Smooth u.val := ⟨hcd,hcp⟩
  have hm : 0 < Trials.mass u.val := integral_pos_of_integrable_nonneg_nonzero
    (hcd.continuous.pow 2) hu₁.mass_int (fun _ => sq_nonneg _) (x:=y) (pow_ne_zero _ hy)
  let v := pair hu₁
  have hv : v ∈ tests K := ⟨_,hu₁,hs,rfl⟩
  have hp : 0 < ‖v.1‖ := by
    rw [← pair_mass hu₁] at hm
    exact lt_of_le_of_ne (norm_nonneg _) (fun heq => by
      change 0 < ‖v.1‖^2 at hm
      rw [← heq] at hm
      norm_num at hm)
  refine ⟨‖v.1‖⁻¹ • v,(tests K).smul_mem _ hv,?_,?_⟩
  · change ‖‖v.1‖⁻¹ • v.1‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · change ‖‖v.1‖⁻¹ • v.2‖^2 ≤ b
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,inv_mul_le_iff₀ (by positivity)]
    unfold v
    rw [pair_mass,pair_energy,mul_comm]
    exact he

lemma minimizing_seq (K : Body) :
    ∃ z : ℕ → Pair, (∀ i, z i ∈ tests K) ∧ (∀ i, ‖(z i).1‖ = 1) ∧
      (∀ i, ‖(z i).2‖^2 ≤ eigen K 0 + step i) ∧
      Tendsto (fun i => ‖(z i).2‖^2) atTop (𝓝 (eigen K 0)) := by
  have h (i : ℕ) : ∃ z ∈ tests K, ‖z.1‖ = 1 ∧ ‖z.2‖^2 ≤ eigen K 0 + step i := by
    obtain ⟨b,hb,hl⟩ := exists_lt_of_csInf_lt
      (show {b | admissible K 0 b}.Nonempty from Trials.exists_admissible K 0)
      (show eigen K 0 < eigen K 0 + step i from lt_add_of_pos_right _ (step_pos i))
    obtain ⟨z,hz,hn,he⟩ := normalized_test hb
    exact ⟨z,hz,hn,he.trans hl.le⟩
  choose z hz hn he using h
  refine ⟨z,hz,hn,he,?_⟩
  have hl (i : ℕ) : eigen K 0 ≤ ‖(z i).2‖^2 := by
    have hzi : z i ∈ H0 K := (tests K).le_topologicalClosure (hz i)
    simpa only [hn i,one_pow,mul_one] using lower hzi
  have ht : Tendsto (fun i => eigen K 0 + step i) atTop (𝓝 (eigen K 0)) := by
    simpa using step_lim.const_add (eigen K 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hl he

lemma gradient_cauchy {z : ℕ → Pair} {u : Scalar} (hz : ∀ i, z i ∈ H0 K)
    (hu : ‖u‖ = 1) (ht : Tendsto (fun i => (z i).1) atTop (𝓝 u))
    (hg : Tendsto (fun i => ‖(z i).2‖^2) atTop (𝓝 (eigen K 0))) :
    CauchySeq (fun i => (z i).2) := by
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b,b),fun _ h => h.1⟩
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b,b),fun _ h => h.2⟩
  let B := fun p : ℕ × ℕ =>
    2*(‖(z p.1).2‖^2 + ‖(z p.2).2‖^2) - eigen K 0 * ‖(z p.1).1 + (z p.2).1‖^2
  have hlim : Tendsto B atTop (𝓝 0) := by
    have h := (((hg.comp h₁).add (hg.comp h₂)).const_mul 2).sub
      ((((ht.comp h₁).add (ht.comp h₂)).norm.pow 2).const_mul (eigen K 0))
    rw [norm_add_sq_real,real_inner_self_eq_norm_sq,hu] at h
    rw [show 2*(eigen K 0 + eigen K 0) - eigen K 0 * (1^2 + 2*1^2 + 1^2) = 0 by ring] at h
    exact h
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hr : Tendsto (fun p => Real.sqrt (B p)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hlim.sqrt
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hr
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  have h := lower ((H0 K).add_mem (hz p.1) (hz p.2))
  simp only [Prod.fst_add,Prod.snd_add] at h
  unfold B
  linarith only [h,parallelogram_law_with_norm ℝ (z p.1).2 (z p.2).2]

theorem exists_minimizer (h : Inputs) (K : Body) :
    ∃ z ∈ H0 K, ‖z.1‖ = 1 ∧ ‖z.2‖^2 = eigen K 0 := by
  obtain ⟨z,hz,hn,he,ht⟩ := minimizing_seq K
  let C := eigen K 0 + 2
  have hne := eigen_nonneg K 0
  have hu (i) : ‖(z i).1‖ ≤ C := by rw [hn]; unfold C; linarith
  have hv (i) : ‖(z i).2‖ ≤ C := by
    have hstep : step i ≤ 1 := by
      unfold step
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    unfold C
    nlinarith [he i,sq_nonneg (‖(z i).2‖ - 1)]
  obtain ⟨φ,u,hφ,hlim⟩ := h.compact K z C hz hu hv
  have hunit : ‖u‖ = 1 := tendsto_nhds_unique hlim.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hn _).symm))
  have hf : ∀ i, z (φ i) ∈ H0 K := fun i => (tests K).le_topologicalClosure (hz (φ i))
  have hg := ht.comp hφ.tendsto_atTop
  obtain ⟨v,htv⟩ := cauchySeq_tendsto_of_complete
    (gradient_cauchy (z:=fun i => z (φ i)) hf hunit hlim hg)
  have hconv : Tendsto (fun i => z (φ i)) atTop (𝓝 (u,v)) := hlim.prodMk_nhds htv
  have hmem : (u,v) ∈ H0 K :=
    (tests K).isClosed_topologicalClosure.mem_of_tendsto hconv (Eventually.of_forall hf)
  exact ⟨(u,v), hmem, hunit, tendsto_nhds_unique (htv.norm.pow 2) hg⟩

end Polygon.Strict
