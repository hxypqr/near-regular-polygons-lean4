import Polygon.OrbitHexWaveMaskJets

/-! Construction of a family of smooth angular windows with uniform
bounds for every derivative, allowing collisions among the centers. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory Metric Finset

variable {a C : ℝ} {B : ℕ → ℝ}

lemma cap_mass (ha : 0 < a) (c : ℝ) : (∫ t, cap ha c t) ≤ 4*a := by
  let U := ball c (2*a)
  have hU : MeasurableSet U := measurableSet_ball
  have hi : Integrable (U.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hU).mpr (integrableOn_const measure_ball_lt_top.ne)
  have he (x : ℝ) : cap ha c x ≤ U.indicator (1 : ℝ → ℝ) x := by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact (cap ha c).le_one
    · rw [Set.indicator_of_notMem hx,(cap ha c).zero_of_le_dist (le_of_not_gt hx)]
  refine (integral_mono (cap ha c).integrable hi he).trans (le_of_eq ?_)
  rw [integral_indicator_one hU,Real.volume_real_ball (by positivity : 0 ≤ 2*a)]
  ring

lemma combine_windows (ha : 0 < a) (hb : ∀ c, Uniform a B (cap ha c)) (S : Finset ℝ) :
    ∃ w : ℝ → ℝ, Uniform a (fun n => (2^n * B n)^S.card) w ∧ Integrable w ∧
      (∫ t, w t) ≤ (4*S.card)*a ∧
      (∀ c ∈ S, ∀ x, dist x c ≤ a → w x = 1) ∧
      (∀ x, (∀ c ∈ S, 2*a ≤ dist x c) → w x = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨contDiff_const,by simp,by simp,?_⟩,integrable_zero _ _ _,by simp⟩
    intro n k _ t
    simp only [iteratedDeriv_const,ite_self,norm_zero,card_empty,pow_zero]
    positivity
  | @insert c S h ih =>
    obtain ⟨u,hu,iu,mu,fu,gu⟩ := ih
    let b := cap ha c
    let w := fun x => 1 - (1 - b x)*(1 - u x)
    have hw : Uniform a (fun n => (2^n * B n)^(insert c S).card) w := by
      rw [show (fun n : ℕ => (2^n * B n)^(insert c S).card) =
        (fun n => 2^n * B n * (2^n * B n)^S.card) by
          funext n;rw [card_insert_of_notMem h,pow_succ']]
      exact ((hb c).compl.mul hu.compl ha).compl
    have he (x : ℝ) : w x ≤ u x + b x := by
      unfold w
      nlinarith [mul_nonneg (hu.small x).1 (b.nonneg (x:=x))]
    have ib : Integrable b := b.integrable
    have iw : Integrable w := (iu.add ib).mono' hw.smooth.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hw.small x).1]; exact he x)
    refine ⟨w,hw,iw,?_,?_,?_⟩
    · refine (integral_mono iw (iu.add ib) he).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add iu ib,card_insert_of_notMem h]
      push_cast
      have mb : (∫ t, b t) ≤ 4*a := cap_mass ha c
      linarith
    · intro d hd x hx
      rcases mem_insert.mp hd with rfl | hd'
      · simp [w,b.one_of_mem_closedBall hx]
      · simp [w,fu d hd' x hx]
    · intro x hx
      simp [w,b.zero_of_le_dist (hx c (mem_insert_self _ _)),gu x
        (fun d hd => hx d (mem_insert_of_mem hd))]

theorem window_family (m : ℕ) :
    ∃ B : ℕ → ℝ, ∀ a : ℝ, 0 < a → ∀ S : Finset ℝ, S.card ≤ m →
      ∀ C : ℝ, 4*(m:ℝ) ≤ C → ∃ w : Profile (C*a), Uniform a B w.f ∧
        (∀ c ∈ S, ∀ x, dist x c ≤ a → w.f x = 1) ∧
        (∀ x, (∀ c ∈ S, 2*a ≤ dist x c) → w.f x = 0) := by
  obtain ⟨A,hA⟩ := cap_jets
  refine ⟨fun n => (2^n * A n)^m,?_⟩
  intro a ha S hs C hc
  obtain ⟨w,hw,iw,mw,fw,gw⟩ := combine_windows ha (hA a ha) S
  have hm (n : ℕ) : 1 ≤ 2^n * A n := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) ((hA a ha 0).large n)
  have hh : 4*(S.card:ℝ) ≤ C := by
    refine le_trans ?_ hc
    gcongr
  refine ⟨⟨w,hw.small,iw,mw.trans (mul_le_mul_of_nonneg_right hh ha.le)⟩,
    ⟨hw.smooth,hw.small,fun n => one_le_pow₀ (hm n),?_⟩,fw,gw⟩
  intro n k hk t
  exact (hw.jets n k hk t).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hm n) hs) (by positivity))

end Polygon.Hexagon.Packet.Strict
