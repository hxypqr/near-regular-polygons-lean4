import Polygon.TailArcNormalsLift

/-! The real angle lifts preserve their cyclic order. At either equality
case in the interval for a directed gap, the corresponding neighbour is
known exactly, so no strict margin at that endpoint is needed. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Filter Topology Real CornerRate Tangential OrbitMark OrbitFactor
open scoped ContDiff
variable {n : ℕ} [NeZero n] {R : Body}

structure NormalOrder (p : space n) : Prop where
  gap : ∀ i, delta p i ∈ Ioo 0 π
  adjacent : ∀ i, theta p i + delta p i = theta p (i+1) ∨
    theta p i + delta p i = theta p (i+1) + 2*π
  between : ∀ i j, i ≠ j → ∃ a ∈ Icc (delta p i) (2*π - delta p (i-1)),
    theta p i + a = theta p j ∨ theta p i + a = theta p j + 2*π

def NormalOrder.order {p : space n} (h : NormalOrder p) : Cyclic (theta p) (delta p) where
  nonempty := inferInstance
  next := Equiv.addRight 1
  gap := h.gap
  adjacent := h.adjacent
  between i j hij := by
    have he : (Equiv.addRight (1 : Fin n)).symm i = i-1 := by
      apply (Equiv.addRight (1 : Fin n)).injective
      simp only [Equiv.apply_symm_apply, Equiv.coe_addRight, sub_add_cancel]
    rw [he]
    exact h.between i j hij

omit [NeZero n] in
private lemma match_normal (hn : 3 ≤ n) {i j : Fin n} {a : ℝ}
    (hi : a = normal i ∨ a = normal i + 2*π)
    (hj : a = normal j ∨ a = normal j + 2*π) : i = j := by
  by_contra h
  apply (regularOrder hn).separated h
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · rw [show normal i - normal j = 0 by linarith, cos_zero]
  · rw [show normal i - normal j = 2*π by linarith, cos_two_pi]
  · rw [show normal i - normal j = -(2*π) by linarith, cos_neg, cos_two_pi]
  rw [show normal i - normal j = 0 by linarith, cos_zero]

private lemma between_eventually (hn : 3 ≤ n) (i j : Fin n) :
    ∀ᶠ p in 𝓝 (0 : space n), i ≠ j → ∃ a ∈ Icc (delta p i) (2*π - delta p (i-1)),
      theta p i + a = theta p j ∨ theta p i + a = theta p j + 2*π := by
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  obtain ⟨a, ⟨ha, hb⟩, he⟩ := (regularOrder hn).between i j hij
  change turn n ≤ a at ha
  change a ≤ 2*π - turn n at hb
  let f (p : space n) := a + tilt p j - tilt p i
  have hc : ContinuousAt f 0 := (continuousAt_const.add
    (tilt_analytic hn j).continuousAt).sub (tilt_analytic hn i).continuousAt
  have hz : f 0 = a := by simp [f, tilt_zero hn]
  have h₁ : ∀ᶠ p in 𝓝 (0 : space n), delta p i ≤ f p := by
    rcases ha.eq_or_lt with h | h
    · have hj : j = i+1 := match_normal hn he (by rw [← h]; exact next_normal hn i)
      exact Eventually.of_forall fun p => by simp only [f, delta, hj, h, le_refl]
    exact ((delta_continuous hn i).eventually_lt hc
      (by rw [hz, delta_zero hn]; exact h)).mono fun _ h' => h'.le
  have h₂ : ∀ᶠ p in 𝓝 (0 : space n), f p ≤ 2*π - delta p (i-1) := by
    rcases hb.eq_or_lt with h | h
    · have hj : j = i-1 := by
        apply match_normal hn he
        rcases prev_normal hn i with h' | h'
        · right; linarith
        left; linarith
      filter_upwards with p
      simp only [f, delta, hj, sub_add_cancel]
      linarith
    exact (hc.eventually_lt (continuousAt_const.sub (delta_continuous hn (i-1)))
      (by change f 0 < 2*π - delta 0 (i-1); rw [hz, delta_zero hn]; exact h)).mono fun _ h' => h'.le
  filter_upwards [h₁, h₂] with p hl hr _
  refine ⟨f p, ⟨hl, hr⟩, ?_⟩
  unfold theta f
  rcases he with he | he
  · left; linarith
  right; linarith

theorem normal_order (hn : 3 ≤ n) : ∀ᶠ p in 𝓝 (0 : space n), NormalOrder p := by
  have hg : ∀ᶠ p in 𝓝 (0 : space n), ∀ i, delta p i ∈ Ioo 0 π := by
    refine eventually_all.mpr fun i => ?_
    exact (delta_continuous hn i).eventually (isOpen_Ioo.mem_nhds
      (by change delta 0 i ∈ Ioo 0 π; rw [delta_zero hn]; exact turn_mem hn))
  filter_upwards [hg, eventually_all.mpr fun i => eventually_all.mpr (between_eventually hn i)]
    with p hp hb
  refine ⟨hp, ?_, hb⟩
  intro i
  unfold theta delta
  rcases next_normal hn i with h | h
  · left; linarith
  right; linarith

end Polygon.Tail.Fan

