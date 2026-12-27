import Polygon.HeatCone

/-! # Specializing a polynomial relation on a linear slice

Remove the largest power of the transverse variable dividing the
relation. Its quotient has nonzero constant coefficient and still
vanishes off the slice. If the complement of the slice is polynomially
dense in the original set, this gives a nonzero relation on the slice. -/

noncomputable section
namespace Polygon.HeatSample
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S T : Set E} {d : ℕ}

theorem Thin.mono (h : Thin S d) (ht : T ⊆ S) : Thin T d := by
  intro L
  obtain ⟨p,hp,hz⟩ := h L
  exact ⟨p,hp,fun v hv => hz v (ht hv)⟩

theorem Thin.union (h : Thin S d) (ht : Thin T d) : Thin (S ∪ T) d := by
  intro L
  obtain ⟨p,hp,hz⟩ := h L
  obtain ⟨q,hq,he⟩ := ht L
  refine ⟨p*q,mul_ne_zero hp hq,fun v hv => ?_⟩
  rw [map_mul]
  exact mul_eq_zero.mpr (hv.imp (hz v) (he v))

private lemma remove_power {R : Type} [CommRing R] {p : Polynomial R} (hp : p ≠ 0) :
    ∃ q : Polynomial R, q.coeff 0 ≠ 0 ∧ ∃ k : ℕ, p = Polynomial.X^k * q := by
  let k := p.natTrailingDegree
  obtain ⟨q,hq⟩ : Polynomial.X^k ∣ p := Polynomial.X_pow_dvd_iff.mpr
    fun _ h => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h
  refine ⟨q,?_,k,hq⟩
  have hn : p.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp
  have he : p.coeff k = q.coeff 0 := by
    rw [hq]
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul q k 0
  exact he ▸ hn

private lemma specialize {p : MvPolynomial (Fin (d+1)) ℝ} (hp : p ≠ 0) :
    ∃ q : MvPolynomial (Fin (d+1)) ℝ, ∃ r : MvPolynomial (Fin d) ℝ, r ≠ 0 ∧
      (∀ (x : Fin d → ℝ) (y : ℝ), y ≠ 0 →
        eval (Fin.cons y x) p = 0 → eval (Fin.cons y x) q = 0) ∧
      ∀ x : Fin d → ℝ, eval (Fin.cons 0 x) q = eval x r := by
  let e := MvPolynomial.finSuccEquiv ℝ d
  have hn : e p ≠ 0 := (map_ne_zero_iff e e.injective).mpr hp
  obtain ⟨u,hu,k,hk⟩ := remove_power hn
  refine ⟨e.symm u,u.coeff 0,hu,?_,?_⟩
  · intro x y hy h
    rw [eval_eq_eval_mv_eval',show finSuccEquiv ℝ d p = _ from hk,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X] at h
    rw [eval_eq_eval_mv_eval',show finSuccEquiv ℝ d (e.symm u) = u from e.apply_symm_apply _]
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hy)
  · intro x
    rw [eval_eq_eval_mv_eval',show finSuccEquiv ℝ d (e.symm u) = u from e.apply_symm_apply _,
      ← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map]

theorem Thin.slice (h : Thin S (d+1)) (a : E →L[ℝ] ℝ)
    (hdense : ∀ (F : Fin (d+1) → E →L[ℝ] ℝ) (q : MvPolynomial (Fin (d+1)) ℝ),
      (∀ v ∈ S, a v ≠ 0 → eval (fun i => F i v) q = 0) →
      ∀ v ∈ S, eval (fun i => F i v) q = 0) : Thin {v | v ∈ S ∧ a v = 0} d := by
  intro L
  let F : Fin (d+1) → E →L[ℝ] ℝ := Fin.cons a L
  have he (v : E) : (fun i => F i v) = Fin.cons (a v) (fun i => L i v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [F]
  obtain ⟨p,hp,hz⟩ := h F
  obtain ⟨q,r,hr,hq,hqr⟩ := specialize hp
  have hq' : ∀ v ∈ S, eval (fun i => F i v) q = 0 := by
    apply hdense
    intro v hv ha
    rw [he]
    exact hq _ _ ha (by rw [← he]; exact hz v hv)
  refine ⟨r,hr,fun v hv => ?_⟩
  have ht := hq' v hv.1
  rw [he,hv.2,hqr] at ht
  exact ht

end Polygon.HeatSample
