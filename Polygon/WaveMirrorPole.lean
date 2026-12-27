import Mathlib

/-! Difference poles of the normalized diffraction weight from §6.
Here A is the numerator sin(π²/ω)/(2ω), β = π/M and β M = π. -/
noncomputable section
namespace Polygon.Wave.Pole
open Real Filter
open scoped Topology

/-- The side-side weight after translating one argument by M. -/
def link (β A u v : ℝ) : ℝ :=
  A * ((cos (β*(v-u)) - cos β)⁻¹ - (cos (β*(v+u)) - cos β)⁻¹)

/-- Untranslated weight in the paper's angular units. -/
def weight (β A x y : ℝ) : ℝ :=
  A * ((-cos β - cos (β*(x-y)))⁻¹ - (-cos β - cos (β*(x+y)))⁻¹)

variable {β A M : ℝ}

lemma weight_symm (β A x y : ℝ) : weight β A x y = weight β A y x := by
  unfold weight
  rw [show β*(x-y) = -(β*(y-x)) by ring, cos_neg, add_comm x y]

lemma weight_period (hM : β*M = π) (A x y : ℝ) :
    weight β A x (y+2*M) = weight β A x y := by
  unfold weight
  rw [show β*(x-(y+2*M)) = β*(x-y)-2*π by rw [← hM]; ring,
    show β*(x+(y+2*M)) = β*(x+y)+2*π by rw [← hM]; ring, cos_sub_two_pi, cos_add_two_pi]

lemma translated (hM : β*M = π) (A u v : ℝ) :
    weight β A (u+M) v = link β A u v := by
  unfold weight link
  rw [show β*(u+M-v) = -(β*(v-u))+π by rw [← hM]; ring,
    show β*(u+M+v) = β*(v+u)+π by rw [← hM]; ring, cos_add_pi, cos_add_pi, cos_neg]
  ring_nf

lemma link_symm (β A u v : ℝ) : link β A u v = link β A v u := by
  unfold link
  rw [show β*(v-u) = -(β*(u-v)) by ring, cos_neg, add_comm v u]

lemma translated_right (hM : β*M = π) (A u v : ℝ) :
    weight β A u (v+M) = link β A u v := by
  rw [weight_symm, translated hM, link_symm]

private def denominator (β a t : ℝ) := cos (β*(a+t))-cos β

private lemma simple {a : ℝ} (hβ : 0 < β) (hs : sin β ≠ 0)
    (ha : cos (β*a) = cos β) :
    Tendsto (fun t => t*(denominator β a t)⁻¹) (𝓝[≠] 0)
      (𝓝 ((-sin (β*a)*β)⁻¹)) := by
  have hz : sin (β*a) ≠ 0 := by
    intro h
    have hh := sin_sq_add_cos_sq (β*a)
    rw [h,ha] at hh
    nlinarith [sin_sq_add_cos_sq β, sq_pos_of_ne_zero hs]
  have hd : HasDerivAt (denominator β a) (-sin (β*a)*β) 0 := by
    unfold denominator
    simpa only [add_zero, mul_one] using
      ((((hasDerivAt_id' (0:ℝ)).const_add a).const_mul β).cos.sub_const (cos β))
  have he : denominator β a 0 = 0 := by simp [denominator,ha]
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).inv₀ (mul_ne_zero (neg_ne_zero.mpr hz) hβ.ne')
  simpa only [slope_def_field, he, sub_zero, div_eq_mul_inv, mul_inv_rev, inv_inv] using ht

private lemma regular {a : ℝ} (ha : cos (β*a) ≠ cos β) :
    Tendsto (fun t => t*(denominator β a t)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have h : ContinuousAt (denominator β a) 0 := by unfold denominator; fun_prop
  have h₀ : denominator β a 0 ≠ 0 := by simpa [denominator] using sub_ne_zero.mpr ha
  have ht := (continuousAt_id.mul (h.inv₀ h₀)).tendsto
  have hm := ht.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  change Tendsto (fun t => t*(denominator β a t)⁻¹) (𝓝[≠] 0)
    (𝓝 ((0 : ℝ) * (denominator β a 0)⁻¹)) at hm
  rwa [zero_mul] at hm

private lemma bounded {a : ℝ} (hβ : 0 < β) (hs : sin β ≠ 0) :
    ∃ c : ℝ, Tendsto (fun t => t*(denominator β a t)⁻¹) (𝓝[≠] 0) (𝓝 c) := by
  by_cases h : cos (β*a) = cos β
  · exact ⟨_,simple hβ hs h⟩
  · exact ⟨_,regular h⟩

private lemma factor (β A u v t : ℝ) :
    t * link β A u (v+t) =
      A * (t * (denominator β (v-u) t)⁻¹ - t * (denominator β (v+u) t)⁻¹) := by
  unfold link denominator
  rw [show v+t-u = v-u+t by ring, show v+t+u = v+u+t by ring]
  ring

def residue (β A : ℝ) := A * (-sin β * β)⁻¹

/-- The simple residue does not depend on the free side angle. -/
theorem simple_link (hβ : 0 < β) (hs : sin β ≠ 0) (u : ℝ)
    (hg : cos (β*(u+1+u)) ≠ cos β) :
    Tendsto (fun t => t * link β A u (u+1+t)) (𝓝[≠] 0) (𝓝 (residue β A)) := by
  have h := ((simple (a := 1) hβ hs (by simp)).sub (regular hg)).const_mul A
  simp only [sub_zero, mul_one] at h
  simpa only [factor, add_sub_cancel_left, residue] using h

lemma residue_ne_zero (hβ : 0 < β) (hs : sin β ≠ 0) (hA : A ≠ 0) : residue β A ≠ 0 :=
  mul_ne_zero hA (inv_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hβ.ne'))

/-- Coinciding side parameters give no pole away from sum divisors. -/
theorem regular_link (hs : sin β ≠ 0) (u : ℝ) (hg : cos (β*(u+u)) ≠ cos β) :
    Tendsto (fun t => t * link β A u (u+t)) (𝓝[≠] 0) (𝓝 0) := by
  have h₀ : cos (β*(u-u)) ≠ cos β := by
    rw [sub_self, mul_zero, cos_zero]
    intro hh
    nlinarith [sin_sq_add_cos_sq β, sq_pos_of_ne_zero hs]
  simpa only [factor, sub_zero, mul_zero] using ((regular h₀).sub (regular hg)).const_mul A

theorem link_at_most_simple (hβ : 0 < β) (hs : sin β ≠ 0) (u v : ℝ) :
    ∃ c : ℝ, Tendsto (fun t => t*link β A u (v+t)) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨x,hx⟩ := bounded (a := v-u) hβ hs
  obtain ⟨y,hy⟩ := bounded (a := v+u) hβ hs
  exact ⟨A*(x-y), by simpa only [factor] using (hx.sub hy).const_mul A⟩

end Polygon.Wave.Pole

