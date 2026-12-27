import Polygon.OrbitWordParamCycle

/-! # Constructing fixed flight times with admissible cuts in a moving circuit -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

def times (l s : Arms m) : Arms m := fun i => l (i-1) - s (i-1) + s i

theorem times_sum (l s : Arms m) : ∑ i, times l s i = ∑ i, l i := by
  have he := sum_defect l (times l s) s
  simp [defect,times] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem axes_times (l s : Arms m) : axes l (times l s) (s 0) = s := by
  funext i
  induction i using Fin.induction with
  | zero => simp [axes]
  | succ i ih =>
    have hd := axes_eq l (times l s) (s 0) i
    have h : i.succ-1 = i.castSucc := by rw [← Fin.coeSucc_eq_succ,add_sub_cancel_right]
    rw [defect,h,ih,show times l s i.succ = l i.castSucc - s i.castSucc + s i.succ by
      rw [times,h]] at hd
    linarith

variable {n : ℕ} [NeZero n]

/-- Keep the propagation times fixed at their undeformed values.
The anchor remains fixed and the other cuts move with the lengths. -/
theorem fixed_times (hn : 3 ≤ n) (D : Circuit n (m+1)) {s : Arms m} (hs : D.Cuts s) :
    ∃ T : Arms m, (∀ i, 0 < T i) ∧ (∑ i, T i) = totalLength D.legs 0 ∧
      axes (lengths D 0) T (s 0) = s ∧
      ∀ᶠ x in 𝓝 (0:space n),
        let u := axes (lengths D x) T (s 0)
        (∀ i, u i ∈ Set.Ioo (0:ℝ) (lengths D x i)) ∧
          ∀ p : ℝ, 0 < p → Nonempty (Chart (lengths D x) T u p) := by
  let T := times (lengths D 0) s
  have he : axes (lengths D 0) T (s 0) = s := axes_times _ s
  refine ⟨T,fun i => add_pos (sub_pos.mpr (hs (i-1)).2) (hs i).1,times_sum _ _,he,?_⟩
  have hc : ContinuousAt (lengths D) 0 :=
    continuousAt_pi.mpr (fun i => ((D.legs i).smooth hn).continuousAt)
  have ha : ContinuousAt (fun l => axes l T (s 0)) (lengths D 0) := by
    rw [continuousAt_pi]
    intro i
    unfold axes
    apply Continuous.continuousAt
    exact continuous_const.add (continuous_finsetSum _ fun j _ => by
      by_cases h : j.val < i.val <;> simp only [h,↓reduceIte] <;> fun_prop)
  have hu : ∀ᶠ x in 𝓝 (0:space n),
      ∀ i, axes (lengths D x) T (s 0) i ∈ Set.Ioo (0:ℝ) (lengths D x i) := by
    apply eventually_all.mpr
    intro i
    have hf := continuousAt_pi.mp (ha.comp hc) i
    have hi : axes (lengths D 0) T (s 0) i ∈ Set.Ioo (0:ℝ) (lengths D 0 i) := by
      rw [he]
      exact hs i
    exact (continuousAt_const.eventually_lt hf hi.1).and
      (hf.eventually_lt (continuousAt_pi.mp hc i) hi.2)
  filter_upwards [hu] with x hx
  exact ⟨hx,fun _ hp => chart hx hp (axes_eq _ _ _)⟩

end Polygon.Transfer.NormalForm
