import Polygon.OrbitHexWaveRidge

/-! Construction of smooth angular cutoffs around arbitrary finite sets
of directions in an unrolled chart. Overlaps cost no extra factor. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory Metric
open scoped ContDiff

variable {a C : ℝ}

lemma bump_mass (ha : 0 < a) (c : ℝ) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ Integrable b ∧
      (∀ x, b x ∈ Set.Icc (0:ℝ) 1) ∧ (∫ t, b t) ≤ 4*a ∧
      (∀ x, dist x c ≤ a → b x = 1) ∧ (∀ x, 2*a ≤ dist x c → b x = 0) := by
  let b : ContDiffBump c := ⟨a,2*a,ha,by linarith⟩
  refine ⟨b,b.contDiff,b.integrable,fun x => ⟨b.nonneg,b.le_one⟩,?_,
    fun x hx => b.one_of_mem_closedBall hx,fun x hx => b.zero_of_le_dist hx⟩
  let U := ball c (2*a)
  have hU : MeasurableSet U := measurableSet_ball
  have hi : Integrable (U.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hU).mpr (integrableOn_const measure_ball_lt_top.ne)
  have he (x : ℝ) : b x ≤ U.indicator (1 : ℝ → ℝ) x := by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact b.le_one
    · rw [Set.indicator_of_notMem hx,b.zero_of_le_dist (le_of_not_gt hx)]
  refine (integral_mono b.integrable hi he).trans (le_of_eq ?_)
  rw [integral_indicator_one hU,Real.volume_real_ball (by positivity : 0 ≤ 2*a)]
  ring

theorem smooth_mask (ha : 0 < a) (S : Finset ℝ) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ Integrable w ∧
      (∀ x, w x ∈ Set.Icc (0:ℝ) 1) ∧ (∫ t, w t) ≤ (4*S.card)*a ∧
      (∀ c ∈ S, ∀ x, dist x c ≤ a → w x = 1) ∧
      (∀ x, (∀ c ∈ S, 2*a ≤ dist x c) → w x = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,contDiff_const,integrable_zero _ _ _,by simp⟩
  | @insert c S h ih =>
    obtain ⟨u,hu,iu,su,mu,fu,gu⟩ := ih
    obtain ⟨b,hb,ib,sb,mb,fb,gb⟩ := bump_mass ha c
    let w := fun x => 1 - (1 - u x)*(1 - b x)
    have hw : ContDiff ℝ ∞ w :=
      contDiff_const.sub ((contDiff_const.sub hu).mul (contDiff_const.sub hb))
    have sw (x : ℝ) : w x ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨hp,hq⟩ := su x
      obtain ⟨hr,hs⟩ := sb x
      constructor
      · exact sub_nonneg.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr hq)
          (sub_le_self _ hr)).trans (sub_le_self _ hp))
      · exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hs))
    have he (x : ℝ) : w x ≤ u x + b x := by
      unfold w
      nlinarith [mul_nonneg (su x).1 (sb x).1]
    have iw : Integrable w := (iu.add ib).mono' hw.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sw x).1]; exact he x)
    refine ⟨w,hw,iw,sw,?_,?_,?_⟩
    · refine (integral_mono iw (iu.add ib) he).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add iu ib,Finset.card_insert_of_notMem h]
      push_cast
      linarith
    · intro d hd x hx
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · simp [w,fb x hx]
      · simp [w,fu d hd' x hx]
    · intro x hx
      simp [w,gb x (hx c (Finset.mem_insert_self _ _)),gu x
        (fun d hd => hx d (Finset.mem_insert_of_mem hd))]

theorem mask (ha : 0 < a) (S : Finset ℝ) (hc : 4*S.card ≤ C) :
    ∃ w : Profile (C*a), ContDiff ℝ ∞ w.f ∧
      (∀ c ∈ S, ∀ x, dist x c ≤ a → w.f x = 1) ∧
      (∀ x, (∀ c ∈ S, 2*a ≤ dist x c) → w.f x = 0) := by
  obtain ⟨u,hu,iu,su,mu,fu,gu⟩ := smooth_mask ha S
  exact ⟨⟨u,su,iu,mu.trans (mul_le_mul_of_nonneg_right hc ha.le)⟩,hu,fu,gu⟩

end Polygon.Hexagon.Packet.Strict
