import Polygon.OrbitRoutePulseBound

/-! # Endpoint series for compact families of delayed Fourier integrals -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Hexagon.Packet
open scoped ContDiff
open Hexagon.Packet.Front (tail)
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z} {d : ℝ}

lemma tail_next {F : ℝ → ℂ} (hd : 0 < d) (hF : ∀ t ∈ Icc 0 d, ContDiffAt ℝ ∞ F t)
    (h₁ : F d = 0) {q : ℝ} (hq : q ≠ 0) :
    tail F d q = (Complex.I / q) * (F 0 + tail (deriv F) d q) := by
  have hf (t : ℝ) (ht : t ∈ uIcc 0 d) : ContDiffAt ℝ ∞ F t :=
    hF t (by rwa [uIcc_of_le hd.le] at ht)
  have hc : ContinuousOn (deriv F) (uIcc 0 d) :=
    fun t ht => (((hf t ht).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y:=(1:ℝ)))).continuousWithinAt
  let w (t : ℝ) := phase (q*t)
  let z := (q:ℂ) * Complex.I
  have hp : Continuous w := by unfold w phase;fun_prop
  have hw (t : ℝ) : HasDerivAt w (z * w t) t := by
    have he := (((hasDerivAt_id' t).const_mul q).ofReal_comp.mul_const Complex.I).cexp
    convert he using 1 <;> first | rfl | (simp [w,z,phase]; ring)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => ((hf t ht).differentiableAt (by simp)).hasDerivAt)
    (fun t _ => hw t) hc.intervalIntegrable ((continuous_const.mul hp).intervalIntegrable _ _)
  have he : (∫ t in (0:ℝ)..d, F t * (z * w t)) = z * tail F d q := by
    unfold tail
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _
  rw [he,h₁,zero_mul,zero_sub,show w 0 = 1 by simp [w,phase],mul_one] at h
  have h' : F 0 + tail (deriv F) d q = -(z * tail F d q) := by
    rw [h]
    unfold tail w
    ring
  rw [h',mul_neg,←mul_assoc]
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  unfold z
  field_simp
  simp

def tailSeries (A : ℕ → Z → ℂ) (k : ℕ) (x : Z) (q : ℝ) :=
  ∑ i ∈ Finset.range k, (Complex.I / q)^(i+1) * A i x

theorem tail_series (hd : 0 < d) (hS : IsCompact S) {A : Z → ℝ → ℂ}
    (ha : ∀ z ∈ S ×ˢ Icc 0 d, ContDiffAt ℝ ∞ (Function.uncurry A) z)
    (hr : ∀ z ∈ S, A z =ᶠ[𝓝 d] fun _ => 0) (k : ℕ) :
    ∃ (B : ℕ → Z → ℂ) (C : ℝ), 0 ≤ C ∧
      (∀ i z, z ∈ S → ContDiffAt ℝ ∞ (B i) z) ∧
      ∀ z ∈ S, ∀ q : ℝ, |q|^(k+1) * ‖tail (A z) d q - tailSeries B k z q‖ ≤ C := by
  induction k generalizing A with
  | zero =>
    obtain ⟨C,hC,h⟩ := uniform_tail hd hS ha
    exact ⟨fun _ _ => 0,C,hC,fun _ _ _ => contDiffAt_const,
      fun z hz q => by simpa [tailSeries] using h z hz q⟩
  | succ k ih =>
    let A' := fun z => deriv (A z)
    have ha' : ∀ z ∈ S ×ˢ Icc 0 d, ContDiffAt ℝ ∞ (Function.uncurry A') z :=
      fun z hz => partial_smooth (ha z hz)
    have hr' (z) (hz : z ∈ S) : A' z =ᶠ[𝓝 d] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr (hr z hz)] with t ht
      change deriv (A z) t = 0
      change A z =ᶠ[𝓝 t] fun _ => 0 at ht
      rw [ht.deriv_eq]
      simp
    obtain ⟨B,C,hC,hB,h⟩ := ih ha' hr'
    let B' : ℕ → Z → ℂ := fun i => Nat.casesOn i (fun z => A z 0) B
    refine ⟨B',C,hC,?_,fun z hz q => ?_⟩
    · intro i z hz
      cases i with
      | zero =>
        exact (ha (z,0) ⟨hz,le_rfl,hd.le⟩).comp z
          (f:=fun y => (y,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)
      | succ i => exact hB i z hz
    by_cases hq : q = 0
    · simpa [hq] using hC
    have hf (t : ℝ) (ht : t ∈ Icc 0 d) : ContDiffAt ℝ ∞ (A z) t :=
      (ha (z,t) ⟨hz,ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)
    have hs : tailSeries B' (k+1) z q = (Complex.I/q) * (A z 0 + tailSeries B k z q) := by
      rw [tailSeries,Finset.sum_range_succ',tailSeries,mul_add,Finset.mul_sum,add_comm]
      simp only [B',zero_add,pow_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs,tail_next hd hf (hr z hz).eq_of_nhds hq,←mul_sub,add_sub_add_left_eq_sub,
      norm_mul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
    have hq' := abs_pos.mpr hq
    rw [pow_succ _ (k+1)]
    convert h z hz q using 1
    unfold A'
    field_simp

end Polygon.Transfer.NormalForm.Cone.Slab
