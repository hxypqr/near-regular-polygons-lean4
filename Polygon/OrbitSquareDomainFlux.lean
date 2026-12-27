import Polygon.OrbitSquareDomainFrame
import Polygon.OrbitSquareDomainSource

/-! The two fluxes in the first variation of energy and their divergence. -/
noncomputable section
namespace Polygon.Square.Domain
open Real Tangential OrbitFactor.Quad.Physical
open Sine hiding wave
open scoped ContDiff

def flux (u v : ℝ) (m n : ℕ) (x y : ℝ) :=
  2 * ((v * center x - u * center y) * (2 * Sine.slope m x * Sine.wave n y) -
    (u * center x + v * center y) * (2 * Sine.wave m x * Sine.slope n y))

def partialFlux (u v : ℝ) (m n : ℕ) (x y : ℝ) :=
  2 * (v * (2 * Sine.slope m x * Sine.wave n y) +
    (v * center x - u * center y) * (-(freq m)^2 * (2 * Sine.wave m x * Sine.wave n y)) -
    (u * (2 * Sine.wave m x * Sine.slope n y) +
    (u * center x + v * center y) * (2 * Sine.slope m x * Sine.slope n y)))

lemma flux_deriv (u v : ℝ) (m n : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => flux u v m n t y) (partialFlux u v m n x y) x := by
  have h₁ := (((center_deriv x).const_mul v).sub_const (u * center y)).mul
    (((slope_deriv m x).const_mul 2).mul_const (Sine.wave n y))
  have h₂ := (((center_deriv x).const_mul u).add_const (v * center y)).mul
    (((wave_deriv m x).const_mul 2).mul_const (Sine.slope n y))
  convert (h₁.sub h₂).const_mul 2 using 1 <;> try rfl
  unfold partialFlux
  ring

def fluxX (u v : ℝ) (m n : ℕ) (p : Plane) := flux u v m n (X p) (Y p)
def fluxY (u v : ℝ) (m n : ℕ) (p : Plane) := flux v u n m (Y p) (X p)

lemma X_smooth : ContDiff ℝ ∞ X :=
  (face (π/4)).toContinuousLinearMap.contDiff.add contDiff_const

lemma Y_smooth : ContDiff ℝ ∞ Y :=
  (CornerRate.tangent (π/4)).toContinuousLinearMap.contDiff.add contDiff_const

lemma fluxX_smooth (u v : ℝ) (m n : ℕ) : ContDiff ℝ ∞ (fluxX u v m n) := by
  have hx := X_smooth
  have hy := Y_smooth
  unfold fluxX flux center Sine.slope Sine.wave
  fun_prop

lemma fluxY_smooth (u v : ℝ) (m n : ℕ) : ContDiff ℝ ∞ (fluxY u v m n) := by
  have hx := X_smooth
  have hy := Y_smooth
  unfold fluxY flux center Sine.slope Sine.wave
  fun_prop

private lemma along {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (p a : Plane) (r : ℝ) :
    fderiv ℝ g p a = deriv (fun t => g (p + (t-r) • a)) r := by
  have ht : HasDerivAt (fun t : ℝ => p + (t-r) • a) a r := by
    simpa using (((hasDerivAt_id' r).sub_const r).smul_const a).const_add p
  have hp : p + (r-r) • a = p := by simp
  have hd := ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ht).deriv
  rw [hp] at hd
  exact hd.symm

private lemma shifted_X (p : Plane) (s t q : ℝ) :
    X (p + q • frame s t) = X p + q*s := by
  simp [X,face_frame,inner_add_left,real_inner_smul_left,frame_inner]
  ring

private lemma shifted_Y (p : Plane) (s t q : ℝ) :
    Y (p + q • frame s t) = Y p + q*t := by
  simp [Y,tangent_frame,inner_add_left,real_inner_smul_left,frame_inner]
  ring

lemma dfluxX (u v : ℝ) (m n : ℕ) (p : Plane) :
    fderiv ℝ (fluxX u v m n) p (frame 1 0) = partialFlux u v m n (X p) (Y p) := by
  rw [along (fluxX_smooth u v m n) p _ (X p)]
  simp only [fluxX,shifted_X,shifted_Y,mul_zero,mul_one,add_zero,add_sub_cancel]
  exact (flux_deriv u v m n (X p) (Y p)).deriv

lemma dfluxY (u v : ℝ) (m n : ℕ) (p : Plane) :
    fderiv ℝ (fluxY u v m n) p (frame 0 1) = partialFlux v u n m (Y p) (X p) := by
  rw [along (fluxY_smooth u v m n) p _ (Y p)]
  simp only [fluxY,shifted_X,shifted_Y,mul_zero,mul_one,add_zero,add_sub_cancel]
  exact (flux_deriv v u n m (Y p) (X p)).deriv

def density (u v : ℝ) (p : Plane) := 2 * (u * center (Y p) + v * center (X p))

lemma divergence (u v : ℝ) (m n : ℕ) (p : Plane) :
    -(fderiv ℝ (fluxX u v m n) p (frame 1 0)) -
      fderiv ℝ (fluxY u v m n) p (frame 0 1) -
      π^2 * ((m:ℝ)^2 + (n:ℝ)^2) * density u v p * wave m n p =
      u * source m n p + v * source n m (exchange p) := by
  rw [dfluxX,dfluxY,source,source,wave_exchange,X_exchange,Y_exchange]
  unfold partialFlux density wave Sine.wave freq
  ring

end Polygon.Square.Domain
