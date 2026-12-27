import Polygon.OrbitSquareDomainParts
import Polygon.OrbitSquareDomainFlux

/-! The actual coefficient of the linearized Dirichlet pencil on the square.
Here the entries of pI−C−Cᵀ and the trace p are evaluated before integration. -/

noncomputable section
namespace Polygon.Square.Domain
open Real MeasureTheory Set Tangential Tail.Physical OrbitFactor.Quad.Physical
open scoped RealInnerProductSpace ContDiff

variable {R : Body}

/-- Linear part of energy minus Λ times mass for the perturbation 2xy(u,v). -/
def firstForm (u v Λ : ℝ) (F G : H R) : ℝ :=
  ∫ p in R.pts,
    let x := Sine.center (X p)
    let y := Sine.center (Y p)
    2 * ((v*x-u*y) * dx F p - (u*x+v*y) * dy F p) * dx G p +
    2 * ((u*y-v*x) * dy F p - (u*x+v*y) * dx F p) * dy G p -
    Λ * density u v p * embed R F p * embed R G p

private lemma integral_pair {f g : Plane → ℝ} (hf : Continuous f) (hg : MemLp g 2 volume) :
    Integrable (fun p => f p * g p) (volume.restrict R.pts) :=
  ((memLp_indicator_iff_restrict R.compact.measurableSet).mp
    (load_memLp R f hf)).integrable_mul (hg.restrict R.pts)

private lemma flux_identity (hR : Regular 4 R) (m n : ℕ) (u v Λ : ℝ) (G : H R) :
    firstForm u v Λ (mode hR m n) G =
      (∫ p in R.pts, fluxX u v m n p * ⟪G.val.val p,frame 1 0⟫) +
      (∫ p in R.pts, fluxY u v m n p * ⟪G.val.val p,frame 0 1⟫) -
      (∫ p in R.pts, Λ * density u v p * wave m n p * embed R G p) := by
  have hx : MemLp (dx G) 2 volume :=
    (face (π/4)).toContinuousLinearMap.comp_memLp G.val.val
  have hy : MemLp (dy G) 2 volume :=
    (CornerRate.tangent (π/4)).toContinuousLinearMap.comp_memLp G.val.val
  have h₁ := integral_pair (R:=R) (fluxX_smooth u v m n).continuous hx
  have h₂ := integral_pair (R:=R) (fluxY_smooth u v m n).continuous hy
  have hw : Continuous (fun p => Λ * density u v p * wave m n p) := by
    have hx' := X_smooth.continuous
    have hy' := Y_smooth.continuous
    unfold density Sine.center wave
    fun_prop
  have h₃ := integral_pair (R:=R) hw (Lp.memLp (embed R G))
  simp_rw [← dx_frame,← dy_frame]
  rw [← integral_add h₁ h₂]
  erw [← integral_sub (h₁.add h₂) h₃]
  apply integral_congr_ae
  filter_upwards [mode_dx hR m n, mode_dy hR m n,
    (mode_embed hR m n).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem R.compact.measurableSet] with p ha hb hc hp
  dsimp only
  simp only [Pi.add_apply]
  rw [ha,hb,hc,indicator_of_mem hp]
  unfold fluxX fluxY flux Sine.wave Sine.slope Sine.freq
  ring

private lemma d_cont {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (a : Plane) :
    Continuous (fun p => fderiv ℝ g p a) :=
  ((hg.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const).continuous

set_option maxHeartbeats 900000 in
theorem firstForm_mode (hR : Regular 4 R) (m n : ℕ) (u v : ℝ) (G : H R) :
    firstForm u v (π^2 * ((m:ℝ)^2 + (n:ℝ)^2)) (mode hR m n) G =
      u * sourceLoad R m n G + v * swapLoad R n m G := by
  let Λ : ℝ := π^2 * ((m:ℝ)^2 + (n:ℝ)^2)
  have hw : Continuous (fun p => Λ * density u v p * wave m n p) := by
    have hx := X_smooth.continuous
    have hy := Y_smooth.continuous
    unfold density Sine.center wave
    fun_prop
  have hh := Lp.memLp (embed R G)
  have h₁ := integral_pair (R:=R) (d_cont (fluxX_smooth u v m n) (frame 1 0)) hh
  have h₂ := integral_pair (R:=R) (d_cont (fluxY_smooth u v m n) (frame 0 1)) hh
  have h₃ := integral_pair (R:=R) hw hh
  have h₄ := integral_pair (R:=R) (source_cont m n) hh
  have h₅ := integral_pair (R:=R) ((source_cont n m).comp exchange_continuous) hh
  rw [flux_identity, directional_parts G _ (fluxX_smooth u v m n),
    directional_parts G _ (fluxY_smooth u v m n), sourceLoad_apply,swapLoad_apply]
  rw [← integral_neg,← integral_neg]
  erw [← integral_add h₁.neg h₂.neg,
    ← integral_sub (h₁.neg.add h₂.neg) h₃,← integral_const_mul,← integral_const_mul,
    ← integral_add (h₄.const_mul u) (h₅.const_mul v)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.comp_apply, Λ,Pi.neg_apply,Pi.add_apply]
  linear_combination embed R G p * divergence u v m n p

theorem firstForm_coeff (hR : Regular 4 R) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u v : ℝ) (k : Mode) :
    firstForm u v (π^2 * ((m:ℝ)^2 + (n:ℝ)^2)) (mode hR m n) (mode hR (k.1+1) (k.2+1)) =
      u * modeCoeff m n k + v * modeCoeff n m k.swap := by
  rw [firstForm_mode,sourceLoad_mode hR hm hn k,swapLoad_mode hR hn hm k]

end Polygon.Square.Domain
