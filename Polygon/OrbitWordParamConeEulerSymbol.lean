import Polygon.OrbitWordParamConeEulerStep

/-! # Mixed distance and frequency symbol estimates for the planar window -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Panel
namespace Panel
variable {u v : Coeff} {D ξ : ℝ}

lemma euler_step (j : ℕ) (f g : ℝ → ℂ) (hξ : ξ ≠ 0)
    (h : ∀ q : ℝ, q ≠ 0 → (q:ℂ)^j * f q = g q)
    {d : ℂ} (hd : HasDerivAt g d ξ) :
    (ξ:ℂ)^(j+1) * deriv f ξ = (ξ:ℂ)*d - (j:ℂ)*g ξ := by
  have hp : HasDerivAt (fun q : ℝ => (q:ℂ)^j) ((j:ℂ)*(ξ:ℂ)^(j-1)) ξ := by
    simpa using! ((hasDerivAt_id' ξ).ofReal_comp.pow j)
  have he : f =ᶠ[𝓝 ξ] fun q => g q / (q:ℂ)^j := by
    filter_upwards [eventually_ne_nhds hξ] with q hq
    rw [← h q hq]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq))).symm
  have hf := (hd.differentiableAt.div hp.differentiableAt
    (pow_ne_zero j (Complex.ofReal_ne_zero.mpr hξ))).congr_of_eventuallyEq he
  have hm : (fun q : ℝ => (q:ℂ)^j * f q) =ᶠ[𝓝 ξ] g := by
    filter_upwards [eventually_ne_nhds hξ] with q hq using h q hq
  have h₁ : (j:ℂ)*(ξ:ℂ)^(j-1)*f ξ + (ξ:ℂ)^j*deriv f ξ = d :=
    ((hp.mul hf.hasDerivAt).congr_of_eventuallyEq hm.symm).unique hd
  rw [← h₁,← h ξ hξ]
  cases j <;> simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,Nat.succ_sub_one,
    pow_zero,pow_succ] <;> ring

theorem higher (hb : 0 ≤ b) (hu : Smooth b u) (hv : Smooth b v)
    (hu₀ : Flat b u) (hv₀ : Flat b v) (k : ℕ) :
    ∃ g l : Coeff, Smooth b g ∧ Smooth b l ∧ Flat b g ∧ Flat b l ∧
      ∀ D : ℝ, 0 < D → ∀ ξ : ℝ, ξ ≠ 0 →
        (ξ:ℂ)^k * iteratedDeriv k (fun q => radialInt b u v q D) ξ = radialInt b g l ξ D := by
  induction k with
  | zero => exact ⟨u,v,hu,hv,hu₀,hv₀,fun _ _ _ _ => by rw [iteratedDeriv_zero,pow_zero,one_mul]⟩
  | succ k ih =>
    obtain ⟨g,l,hg,hl,hg₀,hl₀,he⟩ := ih
    refine ⟨shift (-(k:ℝ)-1/2) g,shift (-(k:ℝ)+1/2) l,hg.shift _,hl.shift _,
      hg₀.shift _,hl₀.shift _,fun D hD ξ hξ => ?_⟩
    rw [iteratedDeriv_succ,euler_step k _ _ hξ (he D hD) (radial_frequency hg hl hD ξ)]
    simpa only [Complex.ofReal_natCast] using euler hb hg hl hg₀ hl₀ hD ξ (k:ℝ)

theorem dcoeffs (W : Slab) (j : ℕ) :
    ∃ u v : Coeff, Smooth (√W.hi) u ∧ Smooth (√W.hi) v ∧ Flat (√W.hi) u ∧ Flat (√W.hi) v ∧
      ∀ D : ℝ, 0 < D → ∀ ξ : ℝ,
      iteratedDeriv j (fun d => W.planeAmplitude d ξ) D = radialInt (√W.hi) u v ξ D := by
  induction j with
  | zero =>
    refine ⟨W.slowA,W.slowB,W.slowA_smooth _,W.slowB_smooth _,flatA W,flatB W,fun D hD ξ => ?_⟩
    rw [iteratedDeriv_zero]
    rw [W.plane_integral (z:=(D,ξ)) hD,radialInt]
    simp only [planeProfile_eq]
  | succ j ih =>
    obtain ⟨g,k,hg,hk,hg₀,hk₀,he⟩ := ih
    refine ⟨slope g,slope k,hg.slope,hk.slope,hg₀.slope,hk₀.slope,fun D hD ξ => ?_⟩
    have hh : iteratedDeriv j (fun d => W.planeAmplitude d ξ) =ᶠ[𝓝 D] radialInt (√W.hi) g k ξ := by
      filter_upwards [eventually_gt_nhds hD] with z hz using he z hz ξ
    rw [iteratedDeriv_succ,hh.deriv_eq,deriv_radialInt hg hk ξ hD]

end Panel

theorem plane_symbol (W : Slab) (ha : 0 < a) (L : ℝ) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Icc a L, ∀ ξ : ℝ, ξ ≠ 0 →
      |ξ|^k * ‖iteratedDeriv k (fun q => iteratedDeriv j (fun d => W.planeAmplitude d q) D) ξ‖
        ≤ C*(1+√|ξ|) := by
  obtain ⟨u,v,hu,hv,hu₀,hv₀,he⟩ := dcoeffs W j
  obtain ⟨g,l,hg,hl,_,_,hh⟩ := higher (sqrt_nonneg W.hi) hu hv hu₀ hv₀ k
  obtain ⟨C,hC,hc⟩ := radial_bound ha (sqrt_nonneg W.hi) hg hl L
  refine ⟨C,hC,fun D hd ξ hξ => ?_⟩
  have hD := ha.trans_le hd.1
  have h₁ := congrArg norm (hh D hD ξ hξ)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs] at h₁
  simp_rw [he D hD]
  exact h₁.trans_le (hc D hd ξ)

end Slab


end Polygon.Transfer.NormalForm.Cone
