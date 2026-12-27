import Polygon.OrbitWordParamConeLineDecay

/-! # Nonstationarity for a pair of actual planar slab factors -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}


variable {D E : Z → ℝ → ℝ} {p q : Z → ℝ} {f : Z → ℝ → ℂ}

def opposite (D E : Z → ℝ → ℝ) (p q : Z → ℝ) (z : Z) (t : ℝ) :=
  p z * deriv (D z) t + q z * deriv (E z) t

def combined (D E : Z → ℝ → ℝ) (p q : Z → ℝ) (T : ℝ) (z : Z) (t : ℝ) :=
  p z * (D z t - T) + q z * (E z t - T)

def twoAmp (W V : Slab) (D E : Z → ℝ → ℝ) (p q : Z → ℝ) (f : Z → ℝ → ℂ) : Fam Z :=
  (fun _ => f) * Mode W D p 0 * Mode V E q 0

def pass (W V : Slab) (D E : Z → ℝ → ℝ) (p q : Z → ℝ) (f : Z → ℝ → ℂ)
    (T h : ℝ) (z : Z) :=
  ∫ t in (0:ℝ)..1, f z t * W.planar (D z t) h (p z) T * V.planar (E z t) h (q z) T

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
lemma pass_eq (W V : Slab) (D E : Z → ℝ → ℝ) (p q : Z → ℝ) (f : Z → ℝ → ℂ)
    (T : ℝ) (hh : 0 < h) (z : Z) :
    pass W V D E p q f T h z =
      (↑h:ℂ)⁻¹ * chart (combined D E p q T) (twoAmp W V D E p q f) h z := by
  rw [pass,chart,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [W.semi_phase hh,V.semi_phase hh,signal,combined,add_div,phase_add]
  have he : (↑(√h):ℂ)⁻¹ * (↑(√h):ℂ)⁻¹ = (h:ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,mul_self_sqrt hh.le]
  rw [← he,show p z / h * (D z t - T) = p z * (D z t - T) / h by ring,
    show q z / h * (E z t - T) = q z * (E z t - T) / h by ring]
  simp only [twoAmp,Mode,iteratedDeriv_zero,Pi.mul_apply]
  ring

lemma combined_deriv (hD : Regular S D) (hE : Regular S E) (T : ℝ) (p q : Z → ℝ)
    {z : Z} (hz : z ∈ S) {t : ℝ} (ht : t ∈ Icc 0 1) :
    deriv (combined D E p q T z) t = opposite D E p q z t := by
  have h₁ := (hD.at_time hz ht).differentiableAt (by simp)
  have h₂ := (hE.at_time hz ht).differentiableAt (by simp)
  exact (((h₁.hasDerivAt.sub_const T).const_mul (p z)).add
    ((h₂.hasDerivAt.sub_const T).const_mul (q z))).deriv

theorem planar_pass (W V : Slab) (hS : IsCompact S) (hD : Regular S D) (hE : Regular S E)
    (hd : ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, 0 < D z t)
    (he : ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, 0 < E z t)
    (hp : ∀ z ∈ S, ContDiffAt ℝ ∞ p z) (hq : ∀ z ∈ S, ContDiffAt ℝ ∞ q z)
    (hnp : ∀ z ∈ S, p z ≠ 0) (hnq : ∀ z ∈ S, q z ≠ 0)
    (hf : Regular S f) (hf₀ : ∀ z ∈ S, ∀ t ∈ ({0,1} : Set ℝ), f z =ᶠ[𝓝 t] fun _ => 0)
    (hg : ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, opposite D E p q z t ≠ 0)
    (T : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ S,
      ‖pass W V D E p q f T h z‖ ≤ C*h^k := by
  have hP : Regular S (combined D E p q T) := by
    intro w hw
    exact (((hp _ hw.1).comp w (f:=Prod.fst) contDiffAt_fst).mul
      ((hD w hw).sub contDiffAt_const)).add
        (((hq _ hw.1).comp w (f:=Prod.fst) contDiffAt_fst).mul ((hE w hw).sub contDiffAt_const))
  have h₁ : ContinuousOn p S := fun _ hz => (hp _ hz).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn q S := fun _ hz => (hq _ hz).continuousAt.continuousWithinAt
  have hF : Piece S (twoAmp W V D E p q f) :=
    ((Piece.fixed hf).mul (Piece.mode W 0 hD hd h₁ hnp)).mul (Piece.mode V 0 hE he h₂ hnq)
  have hz : flat (twoAmp W V D E p q f) S := by
    intro h hh z hz t ht
    filter_upwards [hf₀ z hz t ht] with y hy
    simp only [twoAmp,Pi.mul_apply,hy,zero_mul]
  obtain ⟨C,hC,hc⟩ := decay hS hP
    (fun z hz t ht => by rw [combined_deriv hD hE T p q hz ht];exact hg z hz t ht) hF hz (k+1)
  refine ⟨C,hC,fun h hh z hz => ?_⟩
  rw [pass_eq _ _ _ _ _ _ _ _ hh.1,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hh.1,inv_mul_le_iff₀ hh.1]
  exact (hc h hh z hz).trans_eq (by ring)

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
