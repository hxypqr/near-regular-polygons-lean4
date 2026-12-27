import Polygon.OrbitEdgeLink
import Polygon.OrbitEdgeResidue

/-! # Side links in a mirror wrap

At displacement one a same-sign link has the common nonzero residue.
An opposite-sign link is regular when n is not six. At displacement
zero both types are regular. All sum divisors are excluded by the
single genericity condition on the free side parameter.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Real Filter Topology Wave

inductive Contact
  | absent
  | same
  | opposite
  deriving DecidableEq

variable {n : ℕ} {u : ℝ}

theorem opposite_free (hn : 5 ≤ n) (hu : Mirror.Generic u) (j : ℤ) :
    cos (beta n * (2*u+j)) ≠ -cos (beta n) := by
  intro h
  have he : cos (beta n * (2*u+j) + π) = cos (beta n) := by
    rw [cos_add_pi,h,neg_neg]
  obtain ⟨k,hk|hk⟩ := Real.cos_eq_cos_iff.mp he
  · rw [← (beta_spec hn).1] at hk
    apply hu (4*(1-k*(n-2)-j)-2*(n-2:ℤ))
    apply mul_left_cancel₀ (beta_spec hn).2.1.ne'
    push_cast
    unfold M at hk
    linear_combination -4*hk
  · rw [← (beta_spec hn).1] at hk
    apply hu (4*(k*(n-2)-1-j)-2*(n-2:ℤ))
    apply mul_left_cancel₀ (beta_spec hn).2.1.ne'
    push_cast
    unfold M at hk
    linear_combination 4*hk

theorem opposite_shift (hn : 5 ≤ n) (h₆ : n ≠ 6) : cos (beta n) ≠ 0 := by
  have ht : beta n ∈ Set.Icc 0 π :=
    ⟨(beta_spec hn).2.1.le,(div_lt_self pi_pos (M_gt hn)).le⟩
  intro hz
  have he := strictAntiOn_cos.injOn ht
    (show π/2 ∈ Set.Icc 0 π by constructor <;> linarith [pi_pos])
    (hz.trans cos_pi_div_two.symm)
  have hs := (beta_spec hn).1
  rw [he,M] at hs
  have hx : (n:ℝ) = 6 := by
    apply mul_left_cancel₀ pi_pos.ne'
    linear_combination 4*hs
  exact h₆ (by exact_mod_cast hx)

namespace Contact

def factor (n : ℕ) (u v : ℝ) : Contact → ℝ
  | absent => 1
  | same => Pole.link (beta n) (amplitude n) u v
  | opposite => Pole.weight (beta n) (amplitude n) u v

theorem opp_regular {w : ℝ}
    (hd : cos (beta n * (u-w)) ≠ -cos (beta n))
    (hs : cos (beta n * (u+w)) ≠ -cos (beta n)) :
    ContinuousAt (fun s => factor n u (w+s) opposite) 0 := by
  simp only [factor,Pole.weight]
  refine continuousAt_const.mul ((ContinuousAt.inv₀ (by fun_prop) ?_).sub
    (ContinuousAt.inv₀ (by fun_prop) ?_))
  · simp only [add_zero];exact sub_ne_zero.mpr (Ne.symm hd)
  · simp only [add_zero];exact sub_ne_zero.mpr (Ne.symm hs)

theorem opposite_one (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Mirror.Generic u) :
    ContinuousAt (fun s => factor n u (u+1+s) opposite) 0 := by
  apply opp_regular
  · rw [show u-(u+1) = -1 by ring,mul_neg_one,cos_neg]
    exact fun h => opposite_shift hn h₆ (by linarith)
  · rw [show u+(u+1) = 2*u+(1:ℤ) by push_cast;ring]
    exact opposite_free hn hu 1

theorem at_zero (hn : 5 ≤ n) (hu : Mirror.Generic u) (c : Contact) :
    ContinuousAt (fun t => factor n u (u+t) c) 0 := by
  have hs := (beta_spec hn).2.2
  have hsq := sin_sq_add_cos_sq (beta n)
  cases c with
  | absent => exact continuousAt_const
  | opposite =>
    apply opp_regular
    · rw [sub_self,mul_zero,cos_zero]
      intro h
      nlinarith [sq_pos_of_ne_zero hs]
    · rw [show u+u = 2*u+(0:ℤ) by push_cast;ring]
      exact opposite_free hn hu 0
  | same =>
    simp only [factor,Pole.link]
    refine continuousAt_const.mul ((ContinuousAt.inv₀ (by fun_prop) ?_).sub
      (ContinuousAt.inv₀ (by fun_prop) ?_))
    · simp only [add_zero,sub_self,mul_zero,cos_zero]
      intro h
      nlinarith [sq_pos_of_ne_zero hs]
    · rw [add_zero,show u+u = 2*u+(0:ℤ) by push_cast;ring]
      exact sub_ne_zero.mpr (pole_free hn hu 0)

theorem punctured (hn : 5 ≤ n) (u : ℝ) (c : Contact) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ContinuousAt (fun s => factor n (u+1+s) (u+t) c) 0 := by
  obtain ⟨hm,hβ,hs⟩ := beta_spec hn
  cases c with
  | absent => exact Eventually.of_forall fun _ => continuousAt_const
  | same => exact Pole.link_continuous hβ hs _ _ _
  | opposite =>
    filter_upwards [Pole.link_continuous hβ hs (amplitude n) (u+1-M n) u] with t ht
    have he : (fun s => factor n (u+1+s) (u+t) opposite) =
        fun s => Pole.link (beta n) (amplitude n) (u+1-M n+s) (u+t) := by
      ext s
      rw [factor,← Pole.translated hm]
      ring_nf
    rw [he]
    exact ht

end Contact
end Closing
end OrbitMark
end Polygon
