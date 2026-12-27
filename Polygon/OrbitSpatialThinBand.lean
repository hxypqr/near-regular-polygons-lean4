import Polygon.OrbitWordParamSchedule
import Polygon.OrbitHexWaveSommerfeldSlotBox

/-! # All time slots can be confined to an arbitrarily narrow interval around unit frequency -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open scoped ContDiff

lemma narrow_cutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ C : Cutoff, Away C ∧ (∀ x, C.band.weight x ≠ 0 → dist x 1 < b) ∧
      (∀ x, dist x 1 ≤ a → C.chi 3 x = 1) ∧ ∀ x, ‖C.chi 3 x‖ ≤ 1 := by
  let g : ContDiffBump (1:ℝ) := ⟨a,b,ha,hab⟩
  have he (x : ℝ) (hx : dist x 1 ≤ a) : g x = 1 :=
    g.one_of_mem_closedBall hx
  have hz (x : ℝ) (hx : x < 1-b) : g x = 0 := by
    apply g.zero_of_le_dist
    rw [Real.dist_eq]
    exact (show b ≤ -(x-1) by linarith).trans (neg_le_abs _)
  let w := fun x => g x / x ^ ((↑(3:ℕ):ℝ)/2)
  have hn (x : ℝ) (hx : w x ≠ 0) : 1-b ≤ x := by
    by_contra! ht
    exact hx (by simp [w,hz x ht])
  have hp (x : ℝ) (hx : w x ≠ 0) : 0 < x :=
    lt_of_lt_of_le (sub_pos.mpr hb) (hn x hx)
  have hs (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ w x :=
    g.contDiff.contDiffAt.div (contDiffAt_id.rpow
      (contDiffAt_const (c:=(↑(3:ℕ):ℝ)/2)) hx.ne') (Real.rpow_pos_of_pos hx _).ne'
  have hc : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : 0 < x
    · exact (hs _ hx).continuousAt
    refine (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (show x < 1-b by linarith)] with y hy
    simp [w,hz y hy]
  have hk : HasCompactSupport w :=
    HasCompactSupport.intro g.hasCompactSupport.isCompact fun x hx => by
      simp [w,image_eq_zero_of_notMem_tsupport hx]
  have hw (x : ℝ) : 0 ≤ w x := by
    by_cases hx : w x = 0
    · exact hx.ge
    exact div_nonneg g.nonneg (Real.rpow_pos_of_pos (hp _ hx) _).le
  have hr' : w 1 ≠ 0 := div_ne_zero (show g 1 ≠ 0 by rw [he _ (by simpa using ha.le)]; exact one_ne_zero)
    (Real.rpow_pos_of_pos one_pos _).ne'
  let D : Cutoff := ⟨⟨w,hc,hk,hw,hp,1,hr'⟩,hs⟩
  have eqg (x : ℝ) : D.chi 3 x = g x := by
    change g x / x ^ ((↑(3:ℕ):ℝ)/2) * _ = g x
    by_cases hx : 0 < x
    · exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne'
    simp [hz x (by linarith)]
  refine ⟨D,⟨1-b,sub_pos.mpr hb,hn⟩,?_,fun x hx => (eqg x).trans (he x hx),fun x => ?_⟩
  · intro x hx
    by_contra! hge
    exact hx (show w x = 0 by simp [w,g.zero_of_le_dist (show g.rOut ≤ dist x 1 from hge)])
  rw [eqg,norm_of_nonneg g.nonneg]
  exact g.le_one

lemma adjusted_support {m j : ℕ} [NeZero m] (B : CircuitFamily N m j) (hc : Away C)
    {x : ℝ} (hx : (adjusted B hc).band.weight x ≠ 0) : C.band.weight x ≠ 0 := by
  obtain ⟨δ,hδ,hh⟩ := adjusted_away B hc
  have hp : 0 < x := hδ.trans_le (hh x hx)
  have h : (adjusted B hc).chi 3 x ≠ 0 :=
    mul_ne_zero hx (Real.rpow_pos_of_pos hp _).ne'
  rw [adjusted_chi] at h
  exact fun he => h (by simp [Cutoff.chi,he])


theorem thin_band {m j : ℕ} [NeZero m] (B : CircuitFamily N m j) {ε : ℝ} (he : 0 < ε) :
    ∃ (C D : Cutoff) (hc : Away C), Surrounds D (adjusted B hc) ∧
      ∀ a : TimeSlot, ∀ x : ℝ, (a.bandpass (adjusted B hc) D).band.weight x ≠ 0 →
        dist x 1 < ε := by
  let d := min ε 1 / 2
  have hd : 0 < d := by unfold d; positivity
  have h₁ : d < 1 := (half_lt_self (lt_min he one_pos)).trans_le (min_le_right ..)
  have h₂ : d < ε := (half_lt_self (lt_min he one_pos)).trans_le (min_le_left ..)
  obtain ⟨D,hd',hs,hp,hb⟩ := narrow_cutoff (half_pos hd) (half_lt_self hd) h₁
  obtain ⟨C,hc,hc',_⟩ := narrow_cutoff (half_pos (half_pos hd)) (half_lt_self (half_pos hd))
    ((half_lt_self hd).trans h₁)
  have hf : Surrounds D (adjusted B hc) :=
    ⟨hd',fun x hx => hp x (hc' x (adjusted_support B hc hx)).le,hb⟩
  exact ⟨C,D,hc,hf,fun a x hx => (hs x (a.bandpass_subset hf hx)).trans h₂⟩

end Polygon.Transfer.NormalForm.Sectors

