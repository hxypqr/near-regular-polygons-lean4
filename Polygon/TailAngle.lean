import Polygon.TailDifference

/-! The change in argument at the two rays is computed by real arctangents. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real MeasureTheory

def angle (a s : ℝ) := arctan (2*s/a-1) + arctan (2*s/a+1)
def density (a s : ℝ) := a / ((a-s)^2+s^2)

variable {a : ℝ}

lemma den_ne (ha : a ≠ 0) (s : ℝ) : (a-s)^2+s^2 ≠ 0 := by
  rcases eq_or_ne s 0 with rfl|h
  · simpa using ha
  · positivity

lemma angle_deriv (ha : 0 < a) (s : ℝ) :
    HasDerivAt (angle a) (density a s - density (-a) s) s := by
  have hd := ((hasDerivAt_id' s).const_mul 2).div_const a
  have hm := (hasDerivAt_arctan _).comp s (hd.sub_const 1)
  have hp := (hasDerivAt_arctan _).comp s (hd.add_const 1)
  rw [show density a s - density (-a) s =
    1 / (1 + (2*s/a-1)^2) * (2*1/a) + 1 / (1 + (2*s/a+1)^2) * (2*1/a) by
    unfold density
    have h₁ := den_ne ha.ne' s
    have h₂ := den_ne (neg_ne_zero.mpr ha.ne') s
    field_simp
    ring]
  exact hm.add hp

lemma angle_limit (ha : 0 < a) : Tendsto (angle a) atTop (𝓝 π) := by
  have hg : Tendsto (fun s : ℝ => 2*s/a) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_div_const ha
  have hg' (c : ℝ) : Tendsto (fun s : ℝ => 2*s/a+c) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hg.eventually (eventually_ge_atTop (b-c))] with s hs
    linarith
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (hg' (-1))
  have h' := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (hg' 1)
  have he := h.add h'
  rw [add_halves] at he
  exact he

lemma conjugate_pair (ha : a ≠ 0) (s : ℝ) :
    lo / shift lo a s - hi / shift hi a s = -2*Complex.I * (density a s:ℂ) := by
  have he : shift lo a s * shift hi a s = (((a-s)^2+s^2:ℝ):ℂ) := by
    unfold shift lo hi
    push_cast
    linear_combination -(s:ℂ)^2 * Complex.I_sq
  rw [div_sub_div _ _ (shift_ne lo_on ha s) (shift_ne hi_on ha s),he,density,
    Complex.ofReal_div,← mul_div_assoc]
  congr 1
  unfold shift lo hi
  ring

lemma diff_pair (ha : 0 < a) (s : ℝ) : diff lo a s - diff hi a s =
    -2*Complex.I * ((density a s - density (-a) s:ℝ):ℂ) := by
  rw [Complex.ofReal_sub,mul_sub,← conjugate_pair ha.ne',
    ← conjugate_pair (neg_ne_zero.mpr ha.ne')]
  unfold diff
  ring

lemma diff_integral (ha : 0 < a) :
    (∫ s in Ioi (0:ℝ), diff lo a s) - (∫ s in Ioi (0:ℝ), diff hi a s) =
      -2*Complex.I * (π:ℂ) := by
  have he := (diff_int lo_on ha).integrableOn (s := Ioi 0)
  have he' := (diff_int hi_on ha).integrableOn (s := Ioi 0)
  rw [← integral_sub he he']
  have hd (s : ℝ) (_ : s ∈ Ici (0:ℝ)) : HasDerivAt
      (fun u => -2*Complex.I * (angle a u:ℂ)) (diff lo a s - diff hi a s) s := by
    rw [diff_pair ha]
    exact (angle_deriv ha s).ofReal_comp.const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (he.sub he')
    (((angle_limit ha).ofReal).const_mul _)]
  simp [angle,arctan_neg]

end Polygon.Tail
