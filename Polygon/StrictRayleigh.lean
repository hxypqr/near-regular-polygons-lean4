import Polygon.StrictSpace

/-! The first variational value is a lower bound throughout the
zero-extension space. Equality gives the weak eigenvalue equation. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Module Filter
open scoped Topology ContDiff ENNReal

variable {K : Body} {u : Plane → ℝ} {z : Pair}

lemma test_lower (hu : Trials.Smooth u) (hs : tsupport u ⊆ interior K.pts) :
    eigen K 0 * Trials.mass u ≤ Trials.energy u := by
  by_cases hz : u = 0
  · subst u
    simp [Trials.mass,Trials.energy]
  have hm : 0 < Trials.mass u := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hz
    exact integral_pos_of_integrable_nonneg_nonzero (hu.cd.continuous.pow 2) hu.mass_int
      (fun _ => sq_nonneg _) (x:=x) (pow_ne_zero _ hx)
  apply (le_div_iff₀ hm).mp
  have hbb : BddBelow {b | admissible K 0 b} := ⟨0,fun _ h => admissible_nonneg h⟩
  apply csInf_le hbb
  refine ⟨ℝ ∙ u, by infer_instance,finrank_span_singleton hz,?_⟩
  intro v hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨(hu.scale a).cd,(hu.scale a).cp,
    (tsupport_smul_subset_right (fun _ => a) u).trans hs,?_⟩
  change Trials.energy (a • u) ≤ _ * Trials.mass (a • u)
  rw [Trials.energy_scale a hu,Trials.mass_scale,mul_left_comm,div_mul_cancel₀ _ hm.ne']

lemma lower (hz : z ∈ H0 K) : eigen K 0 * ‖z.1‖^2 ≤ ‖z.2‖^2 := by
  have hc : IsClosed {w : Pair | eigen K 0 * ‖w.1‖^2 ≤ ‖w.2‖^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (s:=(tests K : Set Pair)) ?_ hc hz
  rintro _ ⟨u,hu,hs,rfl⟩
  change eigen K 0 * ‖(pair hu).1‖^2 ≤ ‖(pair hu).2‖^2
  rw [pair_mass,pair_energy]
  exact test_lower hu hs

def Weak (K : Body) (z : Pair) (μ₀ : ℝ) : Prop :=
  ∀ w ∈ H0 K, inner ℝ z.2 w.2 = μ₀ * inner ℝ z.1 w.1

private lemma stationary {A B : ℝ} (h : ∀ t, 0 ≤ t*A+t^2*B) : A = 0 := by
  have hmin : IsLocalMin (fun t => t*A+t^2*B) 0 := by
    apply Eventually.of_forall
    intro t
    simpa using h t
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const A).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const B)
  simpa using hmin.hasDerivAt_eq_zero hd

/-- The Euler–Lagrange identity holds against every H¹₀ test pair. -/
theorem weak_of_equality (hz : z ∈ H0 K)
    (he : eigen K 0 * ‖z.1‖^2 = ‖z.2‖^2) : Weak K z (eigen K 0) := by
  intro w hw
  have h : 2*(inner ℝ z.2 w.2 - eigen K 0 * inner ℝ z.1 w.1) = 0 := by
    apply stationary (B:=‖w.2‖^2 - eigen K 0 * ‖w.1‖^2)
    intro t
    have hq := lower ((H0 K).add_mem hz ((H0 K).smul_mem t hw))
    change eigen K 0 * ‖z.1 + t • w.1‖^2 ≤ ‖z.2 + t • w.2‖^2 at hq
    simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hq
    linarith only [hq,he]
  linarith

/-- The zero extension of a test pair vanishes off the open domain.
This support property survives passage to the L² closure. -/
theorem vanish (hz : z ∈ H0 K) :
    ∀ᵐ x ∂volume, x ∉ interior K.pts → z.1 x = 0 := by
  change z ∈ closure (tests K : Set Pair) at hz
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have he : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∉ interior K.pts → (v n).1 x = 0 := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨u,hu,hs,hpair⟩ := hv n
    rw [← hpair]
    filter_upwards [(scalar_mem hu).coeFn_toLp] with x hx hx'
    exact hx.trans (Trials.away (u:=u) (fun h => hx' (hs h))).1
  have hf : Tendsto (fun i => (v i).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp ht
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [he,hφ] with x hx hφx hx'
  exact tendsto_nhds_unique hφx
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hx (φ i) hx').symm))

end Polygon.Strict
