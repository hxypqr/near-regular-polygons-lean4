import Polygon.Triangle

/-!
# Extraction of short-time heat coefficients

The quotient of each jet by the span of the observations is zero.
On an initial interval, taking three successive limits already isolates
all three coefficients. On any nonempty open interval of positive times
analytic continuation supplies the same conclusion.
-/

noncomputable section
namespace Polygon.JetSpan
open Real Set Filter Module Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def observations (J : ℝ → E) (I : Set ℝ) : Submodule ℝ E :=
  Submodule.span ℝ (J '' I)

variable {J : ℝ → E} {I : Set ℝ} {a b c : E} {d : ℝ} {S : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
lemma observed (ht : I ∈ 𝓝[>] (0:ℝ)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), J t ∈ observations J I := by
  filter_upwards [ht] with t h
  exact Submodule.subset_span ⟨t,h,rfl⟩

private lemma root_lim : Tendsto (fun t => √t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa only [id_eq,sqrt_zero] using hi.sqrt

private lemma take_limit {u : ℝ → E} {v : E} (hu : Tendsto u (𝓝[>] 0) (𝓝 v))
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), a + √t • u t ∈ S) :
    a ∈ S ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), u t ∈ S := by
  have ha : a ∈ S := by
    have ht : Tendsto (fun t => a + √t • u t) (𝓝[>] 0) (𝓝 a) := by
      simpa using (root_lim.smul hu).const_add a
    exact S.closed_of_finiteDimensional.mem_of_tendsto ht h
  refine ⟨ha,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t ht hpos
  have hp := Real.sqrt_pos.mpr (mem_Ioi.mp hpos)
  apply (S.smul_mem_iff hp.ne').mp
  simpa using S.sub_mem ht ha

/-- Successively isolate the constant, square-root and linear terms.
The error after division by t need only tend to zero. -/
theorem extract {r : ℝ → E} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), a + √t • b + t • (c + r t) ∈ S) :
    a ∈ S ∧ b ∈ S ∧ c ∈ S := by
  have hc : Tendsto (fun t => c + r t) (𝓝[>] 0) (𝓝 c) := by
    simpa using hr.const_add c
  have hb : Tendsto (fun t => b + √t • (c + r t)) (𝓝[>] 0) (𝓝 b) := by
    simpa using (root_lim.smul hc).const_add b
  have hm' : ∀ᶠ t in 𝓝[>] (0:ℝ), a + √t • (b + √t • (c + r t)) ∈ S := by
    filter_upwards [hm,self_mem_nhdsWithin] with t ht ht'
    rw [smul_add,smul_smul,Real.mul_self_sqrt (mem_Ioi.mp ht').le,← add_assoc]
    exact ht
  obtain ⟨ha,hm''⟩ := take_limit hb hm'
  obtain ⟨hb',hm'''⟩ := take_limit hc hm''
  exact ⟨ha,hb',S.closed_of_finiteDimensional.mem_of_tendsto hc hm'''⟩

lemma exp_limit (hd : 0 < d) :
    Tendsto (fun t => Real.exp (-d/t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [Function.comp_def,div_eq_mul_inv,neg_mul,pow_zero,one_mul] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hd)

lemma scaled_exp_limit (hd : 0 < d) :
    Tendsto (fun t => t⁻¹ * Real.exp (-d/t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hd)).const_mul d⁻¹
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,pow_one,div_eq_mul_inv,neg_mul,← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]

/-- Normalization U(t) = 4πt Θ(t). -/
def Expansion (J : ℝ → E) (a b c : E) (d : ℝ) : Prop :=
  (fun t => J t - (a + √t • b + t • c)) =O[𝓝[>] (0:ℝ)] fun t => Real.exp (-d/t)

theorem Expansion.mem (h : Expansion J a b c d) (hd : 0 < d)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), J t ∈ S) :
    a ∈ S ∧ b ∈ S ∧ c ∈ S := by
  unfold Expansion at h
  have hr := ((isBigO_refl (fun t : ℝ => t⁻¹) _).smul h).trans_tendsto (scaled_exp_limit hd)
  apply extract hr
  filter_upwards [hm,self_mem_nhdsWithin] with t ht ht'
  rw [smul_add,smul_inv_smul₀ (mem_Ioi.mp ht').ne']
  convert ht using 1
  abel

/-- The raw heat trace expansion of the polygon jet proposition. -/
def TraceExpansion (J : ℝ → E) (a b c : E) (d : ℝ) : Prop :=
  (fun t => J t - (t⁻¹ • a + (√t)⁻¹ • b + c)) =O[𝓝[>] (0:ℝ)] fun t => Real.exp (-d/t)

theorem TraceExpansion.mem (h : TraceExpansion J a b c d) (hd : 0 < d)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), J t ∈ S) :
    a ∈ S ∧ b ∈ S ∧ c ∈ S := by
  unfold TraceExpansion at h
  apply extract (h.trans_tendsto (exp_limit hd))
  filter_upwards [hm,self_mem_nhdsWithin] with t ht ht'
  have hp := mem_Ioi.mp ht'
  have hs : t * (√t)⁻¹ = √t := by
    calc
      _ = (√t * √t) * (√t)⁻¹ := by rw [mul_self_sqrt hp.le]
      _ = √t := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hp).ne' _
  rw [smul_add,smul_sub,smul_add,smul_add,smul_inv_smul₀ hp.ne',smul_smul,hs]
  convert S.smul_mem t ht using 1
  abel

/-- A linear change of jet coordinates preserves the expansion. -/
theorem TraceExpansion.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : TraceExpansion J a b c d) (P : E →ₗ[ℝ] F) :
    TraceExpansion (P ∘ J) (P a) (P b) (P c) d := by
  unfold TraceExpansion at h ⊢
  have ht := (P.toContinuousLinearMap.isBigO_comp _ _).trans h
  simp only [map_sub,map_add,map_smul] at ht
  exact ht

omit [FiniteDimensional ℝ E] in
/-- Finitely many scalar line restrictions with injective joint
evaluation determine the vector-valued jet expansion. -/
theorem TraceExpansion.of_probes {ι : Type*} [Fintype ι]
    (P : E →ₗ[ℝ] (ι → ℝ)) (hinj : Function.Injective P)
    (h : ∀ i, TraceExpansion (fun t => P (J t) i) (P a i) (P b i) (P c i) d) :
    TraceExpansion J a b c d := by
  obtain ⟨L,hL⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hvec : TraceExpansion (P ∘ J) (P a) (P b) (P c) d :=
    isBigO_pi.mpr h
  have hleft (x) : L (P x) = x := DFunLike.congr_fun hL x
  simpa only [Function.comp_def,hleft] using hvec.map L

omit [FiniteDimensional ℝ E] in
/-- Passing from Θ to U preserves the exponential rate. -/
theorem TraceExpansion.normalized {A L C : E}
    (h : TraceExpansion J ((4*π)⁻¹ • A) ((-(8*√π)⁻¹) • L) C d) :
    Expansion (fun t => (4*π*t) • J t) A ((-√π/2) • L) ((4*π) • C) d := by
  have hb : (fun t => 4*π*t) =O[𝓝[>] (0:ℝ)] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound (4*π)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
    rw [norm_one, mul_one, Real.norm_of_nonneg (mul_nonneg (by positivity) ht.1.le)]
    exact mul_le_of_le_one_right (by positivity) ht.2.le
  unfold TraceExpansion at h
  have hr := hb.smul h
  simp only [one_smul] at hr
  refine hr.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp := mem_Ioi.mp ht
  have hs := Real.sqrt_pos.mpr hp
  have he₁ : 4*π*t * (t⁻¹*(4*π)⁻¹) = 1 := by field_simp
  have he₂ : 4*π*t * ((√t)⁻¹*(-(8*√π)⁻¹)) = √t*(-√π/2) := by
    field_simp
    rw [Real.sq_sqrt hp.le, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [smul_sub, smul_add, smul_add, smul_smul t⁻¹, smul_smul (√t)⁻¹,
    smul_smul, smul_smul, he₁, he₂, one_smul, smul_smul, smul_smul]
  rw [mul_comm (4*π) t]

theorem Expansion.initial (h : Expansion J a b c d) (hd : 0 < d) {T : ℝ} (hT : 0 < T) :
    a ∈ observations J (Ioo 0 T) ∧ b ∈ observations J (Ioo 0 T) ∧
    c ∈ observations J (Ioo 0 T) :=
  h.mem hd (observed (Ioo_mem_nhdsGT hT))

theorem TraceExpansion.initial (h : TraceExpansion J a b c d) (hd : 0 < d) {T : ℝ} (hT : 0 < T) :
    a ∈ observations J (Ioo 0 T) ∧ b ∈ observations J (Ioo 0 T) ∧
    c ∈ observations J (Ioo 0 T) :=
  h.mem hd (observed (Ioo_mem_nhdsGT hT))

/-- Analytic continuation after quotienting by the observed subspace.
A single positive accumulation point of the observation times suffices. -/
theorem analytic_mem (hj : AnalyticOnNhd ℝ J (Ioi 0)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hm : ∃ᶠ t in 𝓝[≠] t₀, J t ∈ S) :
    ∀ t, 0 < t → J t ∈ S := by
  letI : IsClosed (S : Set E) := S.closed_of_finiteDimensional
  let q : E →L[ℝ] (E ⧸ S) := S.mkQ.toContinuousLinearMap
  have he (x : E) : q x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero S
  have hq := (q.analyticOnNhd univ).comp hj (mapsTo_univ _ _)
  have hn : ∃ᶠ t in 𝓝[≠] t₀, (q ∘ J) t = (0:E ⧸ S) :=
    hm.mono fun _ ht => (he _).mpr ht
  have hzero : EqOn (q ∘ J) (fun _ => 0) (Ioi 0) :=
    hq.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_Ioi ht₀ hn
  exact fun t ht => (he _).mp (hzero ht)

theorem analytic_observed (hj : AnalyticOnNhd ℝ J (Ioi 0))
    (ho : IsOpen I) (hI : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), J t ∈ observations J I := by
  obtain ⟨s,hs⟩ := hI
  have hm : ∀ᶠ t in 𝓝[≠] s, J t ∈ observations J I := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hs)] with t ht
    exact Submodule.subset_span ⟨t,ht,rfl⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact analytic_mem hj (hpos hs) hm.frequently t ht

/-- Finite selection uses exactly the dimension, with distinct times. -/
theorem select_basis {m : ℕ} (hdim : finrank ℝ E = m) (hs : observations J I = ⊤) :
    ∃ τ : Fin m → ℝ, (∀ i, τ i ∈ I) ∧ Function.Injective τ ∧
      LinearIndependent ℝ (J ∘ τ) ∧ Submodule.span ℝ (range (J ∘ τ)) = ⊤ := by
  classical
  obtain ⟨κ,k,hk,he,hli⟩ := exists_linearIndependent' ℝ (I.restrict J)
  rw [range_restrict] at he
  have hb : ⊤ ≤ Submodule.span ℝ (range (I.restrict J ∘ k)) := by
    rw [he]
    exact hs.ge
  let B := Basis.mk hli hb
  let e := B.indexEquiv (Module.finBasisOfFinrankEq ℝ E hdim)
  let τ : Fin m → ℝ := fun i => k (e.symm i)
  have heq : ⇑(B.reindex e) = J ∘ τ := by
    funext i
    rw [Basis.reindex_apply]
    exact Basis.mk_apply hli hb _
  have hi : LinearIndependent ℝ (J ∘ τ) := heq ▸ (B.reindex e).linearIndependent
  refine ⟨τ, fun i => (k (e.symm i)).property,?_,hi,?_⟩
  · intro i j hij
    exact hi.injective (congrArg J hij)
  · rw [← heq]
    exact (B.reindex e).span_eq

/-- For the unnormalized heat trace, the constants match the
area, perimeter and corner coefficients in the polygon heat formula. -/
theorem polygon_classes {A L C : E}
    (h : TraceExpansion J ((4*π)⁻¹ • A) ((-(8*√π)⁻¹) • L) C d)
    (hd : 0 < d) (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), J t ∈ S) :
    A ∈ S ∧ L ∈ S ∧ C ∈ S := by
  obtain ⟨ha,hb,hc⟩ := h.mem hd hm
  exact ⟨(S.smul_mem_iff (by positivity : (4*π)⁻¹ ≠ 0)).mp ha,
    (S.smul_mem_iff (neg_ne_zero.mpr (by positivity) : (-(8*√π)⁻¹) ≠ 0)).mp hb, hc⟩

/-- Any nonempty open interval of positive times works for an analytic jet. -/
theorem polygon_classes_of_analytic {A L C : E}
    (h : TraceExpansion J ((4*π)⁻¹ • A) ((-(8*√π)⁻¹) • L) C d)
    (hd : 0 < d) (hj : AnalyticOnNhd ℝ J (Ioi 0))
    (ho : IsOpen I) (hI : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    A ∈ observations J I ∧ L ∈ observations J I ∧ C ∈ observations J I :=
  polygon_classes h hd (analytic_observed hj ho hI hpos)

/-- Same conclusion for U(t) = 4πt Θ(t), with an exponentially small
remainder after normalization. -/
theorem normalized_classes {A L C : E}
    (h : Expansion J A ((-√π/2) • L) ((4*π) • C) d)
    (hd : 0 < d) (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), J t ∈ S) :
    A ∈ S ∧ L ∈ S ∧ C ∈ S := by
  obtain ⟨ha,hb,hc⟩ := h.mem hd hm
  exact ⟨ha,(S.smul_mem_iff (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num) : -√π/2 ≠ 0)).mp hb,
    (S.smul_mem_iff (by positivity : 4*π ≠ 0)).mp hc⟩

section Triangle

open Polygon.Triangle
variable {H : ℝ → Jet} {L₀ A₀ : ℝ}

private lemma triangle_top (hL : 0 < L₀) (hA : 0 < A₀) {P : Submodule ℝ Jet}
    (h : area L₀ A₀ ∈ P ∧ perimeter ∈ P ∧ corner ∈ P) : P = ⊤ :=
  heat_span rfl (ratio_area hL hA) h.2.1 h.1 h.2.2 coordinate_span

/-- In the triangle quotient the normalized heat jets span on every
initial interval, solely by their short-time expansion. -/
theorem triangle_span (hL : 0 < L₀) (hA : 0 < A₀)
    (h : Expansion H (area L₀ A₀) ((-√π/2) • perimeter) ((4*π) • corner) d)
    (hd : 0 < d) (hI : I ∈ 𝓝[>] (0:ℝ)) : observations H I = ⊤ :=
  triangle_top hL hA (normalized_classes h hd (observed hI))

theorem triangle_trace_span (hL : 0 < L₀) (hA : 0 < A₀)
    (h : TraceExpansion H ((4*π)⁻¹ • area L₀ A₀) ((-(8*√π)⁻¹) • perimeter) corner d)
    (hd : 0 < d) (hI : I ∈ 𝓝[>] (0:ℝ)) : observations H I = ⊤ :=
  triangle_top hL hA (polygon_classes h hd (observed hI))

lemma triangle_dimension : finrank ℝ Jet = 3 := by
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem triangle_basis (hL : 0 < L₀) (hA : 0 < A₀)
    (h : Expansion H (area L₀ A₀) ((-√π/2) • perimeter) ((4*π) • corner) d)
    (hd : 0 < d) {T : ℝ} (hT : 0 < T) :
    ∃ τ : Fin 3 → ℝ, (∀ i, τ i ∈ Ioo 0 T) ∧ Function.Injective τ ∧
      LinearIndependent ℝ (H ∘ τ) ∧ Submodule.span ℝ (range (H ∘ τ)) = ⊤ :=
  select_basis triangle_dimension (triangle_span hL hA h hd (Ioo_mem_nhdsGT hT))

/-- Three distinct times in any specified open positive time interval
suffice for an analytic trace jet satisfying the triangle asymptotic. -/
theorem triangle_trace_basis (hL : 0 < L₀) (hA : 0 < A₀)
    (h : TraceExpansion H ((4*π)⁻¹ • area L₀ A₀) ((-(8*√π)⁻¹) • perimeter) corner d)
    (hd : 0 < d) (hj : AnalyticOnNhd ℝ H (Ioi 0))
    (ho : IsOpen I) (hI : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    ∃ τ : Fin 3 → ℝ, (∀ i, τ i ∈ I) ∧ Function.Injective τ ∧
      LinearIndependent ℝ (H ∘ τ) ∧ Submodule.span ℝ (range (H ∘ τ)) = ⊤ :=
  select_basis triangle_dimension (triangle_top hL hA
    (polygon_classes_of_analytic h hd hj ho hI hpos))

end Triangle

end Polygon.JetSpan
