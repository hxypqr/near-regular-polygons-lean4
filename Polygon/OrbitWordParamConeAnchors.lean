import Polygon.OrbitWordParamConeGeometry

/-! # Uniform stationary axes from reference cuts on an arbitrary moving circuit -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n] (D : Circuit n (m+1))

/-- Fixed time steps joining the cuts of consecutive reference legs. -/
def duration (s : Arms m) : Arms m := fun i =>
  lengths D 0 (i-1) - s (i-1) + s i

theorem sum_duration (s : Arms m) :
    ∑ i, duration D s i = totalLength D.legs 0 := by
  have he (f : Arms m) : ∑ i, f (i-1) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.subRight (1:Fin (m+1))) f
  unfold duration
  rw [sum_add_distrib,sum_sub_distrib,he,he,sub_add_cancel]
  rfl

/-- Retain the original basepoint, correcting subsequent cuts only by
the cumulative change of leg lengths. -/
def shiftCut (z : space n) (s : Arms m) : Arms m :=
  fun i => s i + (axes (lengths D z) 0 0 i - axes (lengths D 0) 0 0 i)

theorem base_shiftCut (z : space n) (s : Arms m) : shiftCut D z s 0 = s 0 := by
  simp [shiftCut,axes]

theorem shiftCut_zero (s : Arms m) : shiftCut D 0 s = s := by
  funext i
  simp [shiftCut]

theorem shiftCut_exact (z : space n) (s : Arms m) (i : Fin m) :
    defect (lengths D z) (duration D s) (shiftCut D z s) i.succ = 0 := by
  have ha := axes_eq (lengths D z) 0 0 i
  have hb := axes_eq (lengths D 0) 0 0 i
  simp only [defect,duration,shiftCut,Pi.zero_apply] at ha hb ⊢
  linear_combination ha - hb

theorem shiftCut_admits (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ z in 𝓝 (0 : space n), ∀ s : Arms m, Admits (2*a) b (lengths D 0) s →
      Admits a (b+a) (lengths D z) (shiftCut D z s) := by
  have hc : ContinuousAt (lengths D) 0 :=
    continuousAt_pi.mpr (fun i => ((D.legs i).smooth hn).continuousAt)
  have he : ∀ᶠ z in 𝓝 (0 : space n), ∀ i,
      |shiftCut D z 0 i| < a ∧
      |lengths D z i - lengths D 0 i - shiftCut D z 0 i| < a := by
    apply eventually_all.mpr
    intro i
    have hd : ContinuousAt (fun z => shiftCut D z 0 i) 0 := by
      have hh : Continuous (fun l : Arms m => axes l 0 0 i) := by
        unfold axes
        exact continuous_const.add (continuous_finsetSum _ fun j _ => by
          by_cases h : j.val < i.val <;> simp only [h,↓reduceIte] <;> fun_prop)
      exact continuousAt_const.add ((hh.continuousAt.comp hc).sub continuousAt_const)
    have hf : ContinuousAt (fun z => lengths D z i - lengths D 0 i - shiftCut D z 0 i) 0 :=
      ((continuousAt_pi.mp hc i).sub continuousAt_const).sub hd
    exact (hd.abs.eventually (gt_mem_nhds (by simpa [shiftCut] using ha))).and
      (hf.abs.eventually (gt_mem_nhds (by simpa [shiftCut] using ha)))
  filter_upwards [he] with z hz s hs i
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hs i
  obtain ⟨h₅,h₆⟩ := abs_lt.mp (hz i).1
  obtain ⟨h₇,h₈⟩ := abs_lt.mp (hz i).2
  have hu : shiftCut D z s i = s i + shiftCut D z 0 i := by simp [shiftCut]
  rw [hu]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩


end Cone

end Polygon.Transfer.NormalForm
