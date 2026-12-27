import Polygon.HeatCone
import Polygon.OrbitMetricProduct

/-! # Dependence of all rescaled limits of a polynomial family

Adjoin the scale to the observed coordinates and eliminate the parameters.
The leading coefficient in the scale vanishes on the limiting cone.
The parameters themselves need not converge or stay bounded. -/

noncomputable section
namespace Polygon.HeatSample
open Module MvPolynomial Filter Topology

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def Blow (f : V → E) : Set E :=
  {v | ∃ (x : ℕ → V) (s : ℕ → ℝ), Tendsto s atTop atTop ∧
    Tendsto (fun i => s i • f (x i)) atTop (𝓝 v)}

private theorem coordinates [FiniteDimensional ℝ V] {g : V → ℝ}
    (hg : g ∈ OrbitMetric.polys V) (b : Basis (Fin (finrank ℝ V)) ℝ V) :
    ∃ p : MvPolynomial (Fin (finrank ℝ V)) ℝ,
      ∀ x, eval (fun i => b.repr x i) p = g x := by
  induction hg using Algebra.adjoin_induction with
  | mem h hh =>
    obtain ⟨L,rfl⟩ := hh
    refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
    simp only [map_sum,map_mul,eval_X,eval_C]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L (b.sum_repr x)
  | algebraMap r => exact ⟨C r,fun _ => eval_C _⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun x => by rw [map_add,hp,hq];rfl⟩
  | mul _ _ _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p*q,fun x => by rw [map_mul,hp,hq];rfl⟩

variable {d : ℕ}

private theorem dependence
    (q : Option (Fin (d+1)) → MvPolynomial (Option (Fin d)) ℝ) :
    ∃ p : MvPolynomial (Option (Fin (d+1))) ℝ, p ≠ 0 ∧ bind₁ q p = 0 := by
  by_contra! h
  have hi : AlgebraicIndependent ℝ q :=
    algebraicIndependent_iff.mpr (fun p hp => by_contra fun hn => h p hn hp)
  have hc := hi.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,
    Cardinal.mk_fintype,Cardinal.mk_fintype,Fintype.card_option,Fintype.card_option,
    Fintype.card_fin,Fintype.card_fin] at hc
  have hh : d+1+1 ≤ d+1 := by exact_mod_cast hc
  omega

/-- A polynomial relation in the scale and the observed outputs. -/
private theorem graph_relation (p : Fin (d+1) → MvPolynomial (Fin d) ℝ) :
    ∃ q : Polynomial (MvPolynomial (Fin (d+1)) ℝ), q ≠ 0 ∧
      ∀ (s : ℝ) (x : Fin d → ℝ),
        q.eval₂ (eval (fun i => s * eval x (p i))) s = 0 := by
  let g : Option (Fin (d+1)) → MvPolynomial (Option (Fin d)) ℝ :=
    fun o => o.elim (X none) (fun i => X none * rename some (p i))
  obtain ⟨r,hr,he⟩ := dependence g
  refine ⟨optionEquivLeft ℝ (Fin (d+1)) r,?_,fun s x => ?_⟩
  · exact (map_ne_zero_iff _ (optionEquivLeft ℝ (Fin (d+1))).injective).mpr hr
  let y : Option (Fin d) → ℝ := fun o => o.elim s x
  have h (o : Option (Fin (d+1))) :
      eval y (g o) = o.elim s (fun i => s * eval x (p i)) := by
    cases o with
    | none => exact eval_X _
    | some i =>
      change eval y (X none * rename some (p i)) = _
      rw [map_mul,eval_X,eval_rename]
      rfl
  rw [← Polynomial.eval_map,← optionEquivLeft_elim_eval]
  have hh := aeval_bind₁ y g r
  simp only [aeval_eq_eval,h,he,map_zero] at hh
  exact hh.symm

variable {ι : Type}

/-- A root escaping to infinity forces the limiting leading coefficient to vanish.
No assumption is made that specialization preserves the degree. -/
theorem leading_zero (q : Polynomial (MvPolynomial ι ℝ))
    {s : ℕ → ℝ} {x : ℕ → ι → ℝ} {y : ι → ℝ}
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 y))
    (he : ∀ i, q.eval₂ (eval (x i)) (s i) = 0) :
    eval y q.leadingCoeff = 0 := by
  let m := q.natDegree
  let a (k i : ℕ) := eval (x i) (q.coeff k) * (s i)⁻¹^(m-k)
  have ha : Tendsto (fun i => ∑ k ∈ Finset.range m, a k i) atTop (𝓝 0) := by
    have ht (k : ℕ) (hk : k ∈ Finset.range m) : Tendsto (a k) atTop (𝓝 (0:ℝ)) := by
      have hp := ((continuous_eval (q.coeff k)).tendsto y).comp hx
      have hu := hp.mul (hs.inv_tendsto_atTop.pow (m-k))
      rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne',mul_zero] at hu
      exact hu
    simpa using tendsto_finsetSum (Finset.range m) ht
  have hb := ((continuous_eval q.leadingCoeff).tendsto y).comp hx
  have hsum := ha.add hb
  rw [zero_add] at hsum
  apply tendsto_nhds_unique hsum
  apply tendsto_const_nhds.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  change (0:ℝ) = (∑ k ∈ Finset.range m, a k i) + eval (x i) q.leadingCoeff
  have hu := he i
  rw [Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,Polynomial.coeff_natDegree] at hu
  apply mul_right_cancel₀ (pow_ne_zero m hi.ne')
  rw [zero_mul,add_mul,Finset.sum_mul,← hu]
  refine congrArg (· + eval (x i) q.leadingCoeff * s i ^ m) (Finset.sum_congr rfl ?_)
  intro k hk
  have hk' : k ≤ m := (Finset.mem_range.mp hk).le
  unfold a
  rw [inv_pow,pow_sub₀ _ hi.ne' hk',mul_inv_rev,inv_inv]
  field_simp

theorem blow_thin [FiniteDimensional ℝ V] (f : V → E)
    (hf : ∀ l : E →L[ℝ] ℝ, (fun v => l (f v)) ∈ OrbitMetric.polys V) :
    Thin (Blow f) (Module.finrank ℝ V + 1) := by
  intro L
  let b := finBasis ℝ V
  choose p hp using fun i => coordinates (hf (L i)) b
  obtain ⟨q,hq,he⟩ := graph_relation p
  refine ⟨q.leadingCoeff,Polynomial.leadingCoeff_ne_zero.mpr hq,?_⟩
  rintro v ⟨x,s,hs,hv⟩
  have hx : Tendsto (fun k i => L i (s k • f (x k))) atTop (𝓝 (fun i => L i v)) :=
    tendsto_pi_nhds.mpr (fun i => ((L i).continuous.tendsto v).comp hv)
  refine leading_zero q hs hx (fun k => ?_)
  simpa only [hp,map_smul,smul_eq_mul] using he (s k) (fun i => b.repr (x k) i)

end Polygon.HeatSample

