import Polygon.OrbitEdgeContact

/-! # Normalized same-sign contacts in both orientations -/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
namespace Contact
open Real Filter Topology Wave

variable {n : ℕ} {u : ℝ}

def normal (n : ℕ) (s : ℝ) := s / Pole.residue (beta n) (amplitude n)

theorem left (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Mirror.Generic u) (c : Contact) :
    Tendsto (fun s => normal n s * factor n u (u+1+s) c) (𝓝[≠] (0:ℝ))
      (𝓝 (if c = same then 1 else 0)) := by
  obtain ⟨_,hβ,hs⟩ := beta_spec hn
  have hr := Pole.residue_ne_zero hβ hs (amplitude_nonzero hn)
  by_cases hc : c = same
  · subst c
    rw [if_pos rfl]
    have he : cos (beta n * (u+1+u)) ≠ cos (beta n) := by
      rw [show u+1+u = 2*u+(1:ℤ) by push_cast;ring]
      exact pole_free hn hu 1
    have hd := (Pole.simple_link (A:=amplitude n) hβ hs u he).div_const
      (Pole.residue (beta n) (amplitude n))
    rw [div_self hr] at hd
    apply hd.congr'
    filter_upwards with s
    rw [normal,factor];ring
  · rw [if_neg hc]
    have hh : ContinuousAt (fun s => factor n u (u+1+s) c) 0 := by
      cases c with
      | same => exact (hc rfl).elim
      | absent => exact continuousAt_const
      | opposite => exact opposite_one hn h₆ hu
    have ht : ContinuousAt (normal n) 0 := by unfold normal;fun_prop
    have hm := (ht.mul hh).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    simpa only [Pi.mul_def,show normal n 0 = 0 by rw [normal,zero_div],zero_mul] using hm

theorem neg_pair (n : ℕ) (u v : ℝ) (c : Contact) :
    factor n (-u) (-v) c = factor n u v c := by
  cases c with
  | absent => rfl
  | same =>
    rw [factor,factor,Pole.link,Pole.link,show -v - -u = -(v-u) by ring,
      show -v + -u = -(v+u) by ring,mul_neg,cos_neg,mul_neg,cos_neg]
  | opposite =>
    rw [factor,factor,Pole.weight,Pole.weight,show -u - -v = -(u-v) by ring,
      show -u + -v = -(u+v) by ring,mul_neg,cos_neg,mul_neg,cos_neg]

theorem right (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Mirror.Generic u) (c : Contact) :
    Tendsto (fun t => normal n (-t) * factor n (u+1) (u+t) c) (𝓝[≠] (0:ℝ))
      (𝓝 (if c = same then 1 else 0)) := by
  have hv : Mirror.Generic (-(u+1)) := by
    intro k hk
    apply hu (-k-8)
    push_cast
    linarith
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    have h := (hasDerivAt_id' (0:ℝ)).neg.tendsto_nhdsNE (by norm_num)
    simpa only [Pi.neg_def,neg_zero] using h
  apply ((left hn h₆ hv c).comp ht).congr'
  filter_upwards with t
  simp only [Function.comp_apply]
  rw [show -(u+1)+1+ -t = -(u+t) by ring,neg_pair]

end Contact
end Closing
end OrbitMark
end Polygon
