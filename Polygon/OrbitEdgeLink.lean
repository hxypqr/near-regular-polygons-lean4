import Polygon.WaveMirrorIsolation

/-! # The last side-side simple residue before the chord pole

The other two factors are evaluated on the moving rather than the
specialized side parameter. Possible poles in the transverse parameter
are isolated by the nonzero derivative of the cosine denominator.
Terms regular in the first variable drop out.
-/

noncomputable section
namespace Polygon
namespace Wave
open Real Filter Topology Module

namespace Pole
variable {β A M u : ℝ}

private theorem punctured (hβ : 0 < β) (hs : sin β ≠ 0) (a : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), cos (β*(a+t)) ≠ cos β := by
  by_cases h : cos (β*a) = cos β
  · have hz : sin (β*a) ≠ 0 := by
      intro he
      have hh := sin_sq_add_cos_sq (β*a)
      rw [he,h] at hh
      nlinarith [sin_sq_add_cos_sq β,sq_pos_of_ne_zero hs]
    have hd : HasDerivAt (fun t => cos (β*(a+t))) (-sin (β*a)*β) 0 := by
      simpa only [add_zero,mul_one] using
        (((hasDerivAt_id' (0:ℝ)).const_add a).const_mul β).cos
    exact hd.eventually_ne (mul_ne_zero (neg_ne_zero.mpr hz) hβ.ne')
  · have ht : ContinuousAt (fun t => cos (β*(a+t))) 0 := by fun_prop
    exact (ht.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds

theorem link_continuous (hβ : 0 < β) (hs : sin β ≠ 0) (A v w : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ContinuousAt (fun s => link β A (v+s) (w+t)) 0 := by
  filter_upwards [punctured hβ hs (w-v),punctured hβ hs (w+v)] with t h₁ h₂
  have h₁' : cos (β*(w+t-(v+0))) - cos β ≠ 0 := by
    rw [show w+t-(v+0) = w-v+t by ring]
    exact sub_ne_zero.mpr h₁
  have h₂' : cos (β*(w+t+(v+0))) - cos β ≠ 0 := by
    rw [show w+t+(v+0) = w+v+t by ring]
    exact sub_ne_zero.mpr h₂
  unfold link
  exact continuousAt_const.mul (((by fun_prop :
    ContinuousAt (fun s => cos (β*(w+t-(v+s))) - cos β) 0).inv₀ h₁').sub
      ((by fun_prop : ContinuousAt (fun s => cos (β*(w+t+(v+s))) - cos β) 0).inv₀ h₂'))

def approaching (β A M u q t s : ℝ) :=
  let w := u+M+3/2+t
  weight β A (u+1+s+M) (w+M+q) * weight β A (w-q) u

theorem approaching_zero (β A M u q t : ℝ) :
    approaching β A M u q t 0 = chord β A M u q t := by
  simp only [approaching,chord,add_zero]

theorem approaching_continuous (hM : β*M = π) (hβ : 0 < β) (hs : sin β ≠ 0) (A u q : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ContinuousAt (approaching β A M u q t) 0 := by
  filter_upwards [link_continuous hβ hs A (u+1) (u+M+3/2+M+q)] with t ht
  have he : approaching β A M u q t = fun s =>
      link β A (u+1+s) (u+M+3/2+M+q+t) * weight β A (u+M+3/2+t-q) u := by
    ext s
    rw [approaching,translated hM]
    ring_nf
  rw [he]
  exact ht.mul continuousAt_const

end Pole

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup U] [Module ℝ U] {k d : ℕ} {P : Presentation E U k} {a : ℝ → U}
  {β A u : ℝ}

/-- The residue of all terms with an adjacent equal-sign side pair is
the same. An unrestricted regular remainder is allowed. -/
theorem side_residue (hβ : 0 < β) (hs : sin β ≠ 0) (ha : A ≠ 0)
    (hu : cos (β*(u+1+u)) ≠ cos β)
    {B R : ℝ → E → ℝ}
    (hb : ∀ s, Grid.Degree d (B s)) (hr : ∀ s, Grid.Degree d (R s))
    (hc : ∀ x, ContinuousAt (fun s => B s x) 0)
    (hz : ∀ x, Tendsto (fun s => s * R s x) (𝓝[≠] (0:ℝ)) (𝓝 0))
    (h : ∀ᶠ s in 𝓝[≠] (0:ℝ), P.project
      (fun x => Pole.link β A u (u+1+s) * B s x + R s x) ∈ cycleSpan P a d) :
    P.project (B 0) ∈ cycleSpan P a d := by
  apply cancel_factor (Pole.residue_ne_zero hβ hs ha)
  let F := fun (s : ℝ) (x : E) => s * (Pole.link β A u (u+1+s) * B s x + R s x)
  refine limit_in_span (l:=𝓝[≠] (0:ℝ)) (f:=F) (fun s =>
    .scale s (.add (.scale _ (hb s)) (hr s))) (.scale _ (hb 0)) ?_ ?_
  · filter_upwards [h] with s hs'
    exact (show P.project (s • (fun x => Pole.link β A u (u+1+s) * B s x + R s x)) ∈ _
      by rw [map_smul];exact (cycleSpan P a d).smul_mem _ hs')
  · intro x
    have h₁ := ((Pole.simple_link (A:=A) hβ hs u hu).mul
      ((hc x).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)))).add (hz x)
    rw [add_zero] at h₁
    apply h₁.congr'
    filter_upwards with s
    unfold F
    ring

end Wave
end Polygon
