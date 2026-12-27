import Polygon.OrbitWordParamConeApexPower

/-! # Smooth time profiles on the compactified cone family -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Apex
section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {z : X} {x y θ τ E : X → ℝ} {u : X → Angle}

lemma term_smooth (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z)
    (hθ : ContDiffAt ℝ ∞ θ z) (hp : 0 ≤ x z) (hq : x z < y z) :
    ContDiffAt ℝ ∞ (fun p => term (x p) (y p) (θ p)) z :=
  ContDiffAt.div (by fun_prop) (by fun_prop) (term_pos hp hq _).ne'

lemma radial_smooth (hu : ContDiffAt ℝ ∞ u z) (ht : ContDiffAt ℝ ∞ τ z)
    (he : ContDiffAt ℝ ∞ E z) (hx : ContDiffAt ℝ ∞ x z)
    (hw : 0 < (u z).1) (hp : 0 ≤ τ z) (hq : 0 < E z)
    (hX : x z = τ z ^ (κ (u z))⁻¹) :
    ContDiffAt ℝ ∞ (fun p => radial (u p) (τ p) (E p) (x p)) z := by
  have hk : 0 < κ (u z) := div_pos hw pi_pos
  have hκ : ContDiffAt ℝ ∞ (fun p => κ (u p)) z := hu.fst.div_const _
  have hA : ContDiffAt ℝ ∞ (fun p => A (u p)) z :=
    contDiffAt_const.div hu.fst hw.ne'
  have hB : ContDiffAt ℝ ∞ (fun p => B (u p)) z :=
    (contDiffAt_const.mul hu.snd).div hu.fst hw.ne'
  have hb : 0 < base (τ z) (E z) := hp.trans_lt (base_gt _ hq)
  have hs : 0 < (τ z+E z)^2-(τ z)^2 := by nlinarith
  have hD : ContDiffAt ℝ ∞ (fun p => base (τ p) (E p)) z :=
    (ht.add he).add ((((ht.add he).pow 2).sub (ht.pow 2)).sqrt hs.ne')
  have hy := hD.rpow (hκ.inv hk.ne') hb.ne'
  have h₁ : 0 ≤ x z := hX.symm ▸ rpow_nonneg hp _
  have h₂ : x z < base (τ z) (E z) ^ (κ (u z))⁻¹ := by
    rw [hX]
    exact rpow_lt_rpow hp (base_gt _ hq) (inv_pos.mpr hk)
  have hc := (term_smooth hx hy (hA.add hB) h₁ h₂).add (term_smooth hx hy (hA.sub hB) h₁ h₂)
  have hh : 0 < 2*τ z+E z := by positivity
  have hf := hc.div (((contDiffAt_const.mul ht).add he).sqrt hh.ne') (sqrt_pos.mpr hh).ne'
  exact (contDiffAt_const.mul hf).div ((contDiffAt_const.mul hκ).mul contDiffAt_const)
    (show 4*π^2*κ (u z)*√2 ≠ 0 by positivity)
end

abbrev Shape := Angle × ℝ × ℝ
abbrev Lift := Shape × ℝ

def enlarge (z : Shape) : Lift := (z,z.2.2 ^ (κ z.1)⁻¹)
def D (R t : ℝ) := (t^2-R^2)/2

variable (χ : ContDiffBump (0:ℝ))

def high (w : Lift × ℝ) (t : ℝ) : ℂ :=
  let E := D w.1.1.2.1 t * w.2
  ↑((1-χ E) * radial w.1.1.1 w.1.1.2.2 E w.1.2)

def low (p : ℝ × ℝ) (t : ℝ) : ℂ := ↑(localTerm χ (D p.1 t) p.2)

lemma high_smooth {z : Shape} {t v : ℝ} (hw : 0 < z.1.1) (hp : 0 ≤ z.2.2)
    (hv : 0 ≤ v) (hd : 0 < D z.2.1 t) :
    ContDiffAt ℝ ∞ (Function.uncurry (high χ)) ((enlarge z,v),t) := by
  let F := fun y : (Lift × ℝ) × ℝ => D y.1.1.1.2.1 y.2 * y.1.2
  let p := ((enlarge z,v),t)
  have hf : ContDiff ℝ ∞ F := by unfold F D;fun_prop
  have h₀ : 0 ≤ F p := mul_nonneg hd.le hv
  rcases h₀.eq_or_lt with he|he
  · have hz : Function.uncurry (high χ) =ᶠ[𝓝 p] fun _ => 0 := by
      have H : Tendsto F (𝓝 p) (𝓝 (0:ℝ)) := he.symm ▸ hf.continuous.tendsto p
      filter_upwards [H (Metric.closedBall_mem_nhds _ χ.rIn_pos)] with w hw
      have hh : χ (D w.1.1.1.2.1 w.2 * w.1.2) = 1 := χ.one_of_mem_closedBall hw
      simp only [Function.uncurry,high,hh,sub_self,zero_mul,
        Complex.ofReal_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  have hm := radial_smooth (z:=p) (u:=fun w => w.1.1.1.1)
    (τ:=fun w => w.1.1.1.2.2) (x:=fun w => w.1.1.2) (by fun_prop) (by fun_prop)
    hf.contDiffAt (by fun_prop) hw hp he rfl
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
    ((contDiffAt_const.sub (χ.contDiff.contDiffAt.comp p hf.contDiffAt)).mul hm)

lemma low_smooth {R q t : ℝ} (hq : q < D R t) :
    ContDiffAt ℝ ∞ (Function.uncurry (low χ)) ((R,q),t) := by
  let F := fun y : (ℝ × ℝ) × ℝ => D y.1.1 y.2 - y.1.2
  have hf : ContDiff ℝ ∞ F := by unfold F D;fun_prop
  have hp : 0 < F ((R,q),t) := sub_pos.mpr hq
  have h : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => exp y.1.2 * χ y.1.2) := by
    have : ContDiff ℝ ∞ χ := χ.contDiff
    fun_prop
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ((R,q),t)
    (h.contDiffAt.div (hf.contDiffAt.sqrt hp.ne') (sqrt_pos.mpr hp).ne')

end Apex


end Polygon.Transfer.NormalForm.Cone
