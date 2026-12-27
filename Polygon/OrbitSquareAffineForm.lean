import Polygon.OrbitSquareDomainStretch
import Polygon.OrbitSquareIntegralForm

/-! Affine first variation on the physical square. The shear and stretch
terms extend to bounded bilinear forms on the whole energy space. -/

noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Real Tail.Physical Tangential
open scoped RealInnerProductSpace

variable {R : Body} {m n : ℕ}
attribute [local fun_prop] Sine.wave_cont

def affineForm (a b z Λ : ℝ) (F G : H R) : ℝ :=
  2*b * (∫ p in R.pts, dy F p * dy G p - dx F p * dx G p) +
    z * shearTerm F G - 2*a*Λ * ⟪embed R F,embed R G⟫

lemma shear_self_zero (hR : Regular 4 R) (m n : ℕ) :
    shearTerm (mode hR m n) (mode hR m n) = 0 := by
  let F := mode hR m n
  have hs := split_sum hR (f := fun p => dx F p * dy F p + dy F p * dx F p)
    (fun x => 4 * (Sine.slope m x * Sine.wave m x))
    (fun y => Sine.slope n y * Sine.wave n y)
    (fun x => 4 * (Sine.slope m x * Sine.wave m x))
    (fun y => Sine.slope n y * Sine.wave n y) (by
      filter_upwards [mode_dx hR m n,mode_dy hR m n] with p hx hy
      unfold F
      rw [hx,hy]
      unfold Sine.slope Sine.wave Sine.freq
      ring)
  rw [integral_const_mul] at hs
  change _ = 4 * Sine.sc m m * Sine.sc n n + 4 * Sine.sc m m * Sine.sc n n at hs
  change -(∫ p in R.pts, dx F p * dy F p + dy F p * dx F p) = 0
  rw [hs,Sine.sc_diag,Sine.sc_diag]
  ring

lemma stretch_cross_zero (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) :
    (∫ p in R.pts, dy (mode hR m n) p * dy (mode hR n m) p -
      dx (mode hR m n) p * dx (mode hR n m) p) = 0 := by
  let F := mode hR m n
  let G := mode hR n m
  have hs := split_sum hR (f := fun p => dy F p * dy G p - dx F p * dx G p)
    (fun x => Sine.wave m x * Sine.wave n x)
    (fun y => 4 * (Sine.slope n y * Sine.slope m y))
    (fun x => -4 * (Sine.slope m x * Sine.slope n x))
    (fun y => Sine.wave n y * Sine.wave m y) (by
      filter_upwards [mode_dx hR m n,mode_dx hR n m,mode_dy hR m n,mode_dy hR n m]
        with p hx hu hy hv
      unfold F G
      rw [hx,hu,hy,hv]
      unfold Sine.slope Sine.wave Sine.freq
      ring)
  rw [Sine.orthogonal_Icc hm hn,Sine.orthogonal_Icc hn hm,if_neg hne,if_neg hne.symm,
    zero_mul,mul_zero,zero_add] at hs
  exact hs

theorem affine_diag (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (a b z Λ : ℝ) :
    affineForm a b z Λ (mode hR m n) (mode hR m n) =
      -2*a*Λ + b*stretch m n := by
  have ht := stretch_integral hR hm hn
  rw [integral_const_mul] at ht
  simp only [sq] at ht
  rw [affineForm,shear_self_zero,mode_orthogonal hR hm hn hm hn,if_pos ⟨rfl,rfl⟩,← ht]
  ring

theorem affine_cross (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n)
    (a b z Λ : ℝ) :
    affineForm a b z Λ (mode hR m n) (mode hR n m) =
      if (m+n)%2 = 1 then z*Square.off m n else 0 := by
  rw [affineForm,stretch_cross_zero hR hm hn hne,mode_orthogonal hR hm hn hn hm,
    if_neg (fun he => hne he.1),mul_zero,mul_zero,zero_add,sub_zero]
  split
  · next h => rw [D₀ hR (Nat.odd_iff.mpr h)]
  · next h =>
      have hp : m%2 = n%2 := by omega
      rw [shear_integral hR, Sine.sc_same hp.symm, Sine.sc_same hp]
      ring

theorem affine_symm (a b z Λ : ℝ) (F G : H R) :
    affineForm a b z Λ F G = affineForm a b z Λ G F := by
  unfold affineForm shearTerm
  rw [real_inner_comm (embed R G)]
  have h₁ (p : Plane) : dy F p * dy G p - dx F p * dx G p =
      dy G p * dy F p - dx G p * dx F p := by ring
  have h₂ (p : Plane) : dx F p * dy G p + dy F p * dx G p =
      dx G p * dy F p + dy G p * dx F p := by ring
  simp_rw [h₁,h₂]

abbrev OnSquare (R : Body) := Lp ℝ 2 (volume.restrict R.pts)

def componentL (R : Body) (L : Plane →L[ℝ] ℝ) : H R →L[ℝ] OnSquare R :=
  let grad : H R →L[ℝ] Strict.Vector := (Capacity.Dirichlet.space R).subtypeL.comp
    (Capacity.Dirichlet.domain R R).subtypeL
  let comp : Strict.Vector →L[ℝ] M := L.compLpL 2 volume
  (LpToLpRestrictCLM Plane ℝ ℝ volume 2 R.pts).comp (comp.comp grad)

lemma componentL_ae (F : H R) (L : Plane →L[ℝ] ℝ) :
    ⇑(componentL R L F) =ᵐ[volume.restrict R.pts] fun p => L (F.val.val p) :=
  (LpToLpRestrictCLM_coeFn ℝ R.pts (L.compLpL 2 volume F.val.val)).trans
    ((L.coeFn_compLpL F.val.val).filter_mono (ae_mono Measure.restrict_le_self))

def dxL (R : Body) := componentL R (face (π/4)).toContinuousLinearMap
def dyL (R : Body) := componentL R (CornerRate.tangent (π/4)).toContinuousLinearMap

lemma dxL_ae (F : H R) : ⇑(dxL R F) =ᵐ[volume.restrict R.pts] dx F :=
  componentL_ae F (face (π/4)).toContinuousLinearMap

lemma dyL_ae (F : H R) : ⇑(dyL R F) =ᵐ[volume.restrict R.pts] dy F :=
  componentL_ae F (CornerRate.tangent (π/4)).toContinuousLinearMap

private lemma pair_on_square {f g : Plane → ℝ} {F G : OnSquare R}
    (hf : ⇑F =ᵐ[volume.restrict R.pts] f) (hg : ⇑G =ᵐ[volume.restrict R.pts] g) :
    ⟪F,G⟫ = ∫ p in R.pts, f p * g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with p hp hq
  rw [hp,hq,Real.inner_apply,mul_comm]

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

private def combineForms {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b z Λ : ℝ)
    (A B : E →L[ℝ] U) (I : E →L[ℝ] V) : E →L[ℝ] E →L[ℝ] ℝ :=
  (2*b) • ((innerSL ℝ).bilinearComp B B - (innerSL ℝ).bilinearComp A A) -
  z • ((innerSL ℝ).bilinearComp A B + (innerSL ℝ).bilinearComp B A) -
  (2*a*Λ) • (innerSL ℝ).bilinearComp I I

def affineFormL (R : Body) (a b z Λ : ℝ) : H R →L[ℝ] H R →L[ℝ] ℝ :=
  @combineForms (H R) (OnSquare R) M _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace
    _ _ _ _ a b z Λ (dxL R) (dyL R) (embed R)

theorem affineFormL_apply (a b z Λ : ℝ) (F G : H R) :
    affineFormL R a b z Λ F G = affineForm a b z Λ F G := by
  have hi (f g : Plane → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
      IntegrableOn (fun p => f p * g p) R.pts := (hf.integrable_mul hg).integrableOn
  change 2*b * (⟪dyL R F,dyL R G⟫ - ⟪dxL R F,dxL R G⟫) -
    z * (⟪dxL R F,dyL R G⟫ + ⟪dyL R F,dxL R G⟫) -
    2*a*Λ * ⟪embed R F,embed R G⟫ = _
  rw [pair_on_square (dyL_ae F) (dyL_ae G),pair_on_square (dxL_ae F) (dxL_ae G),
    pair_on_square (dxL_ae F) (dyL_ae G),pair_on_square (dyL_ae F) (dxL_ae G),
    affineForm,shearTerm,
    integral_sub (hi _ _ (dy_L2 F) (dy_L2 G)) (hi _ _ (dx_L2 F) (dx_L2 G)),
    integral_add (hi _ _ (dx_L2 F) (dy_L2 G)) (hi _ _ (dy_L2 F) (dx_L2 G)),
    mul_neg,← sub_eq_add_neg]

private lemma bilinear_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : E, |A F G| ≤ C * ‖F‖ * ‖G‖ := by
  refine ⟨‖A‖, A.opNorm_nonneg, fun F G => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((A F).le_opNorm G).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm F) (norm_nonneg _))

theorem affine_bound (R : Body) (a b z Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : H R, |affineForm a b z Λ F G| ≤ C * ‖F‖ * ‖G‖ := by
  simp_rw [← affineFormL_apply]
  exact @bilinear_estimate (H R) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace
    (affineFormL R a b z Λ)

end Polygon.Square.Domain
