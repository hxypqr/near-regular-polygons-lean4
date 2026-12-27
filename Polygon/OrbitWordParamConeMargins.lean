import Polygon.OrbitWordParamConeJoint

/-! # Motion of developed sampling sites in fixed neighborhoods of an interior cut -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral
variable {n m : ℕ} [NeZero n]

abbrev Vars (n m : ℕ) := ((space n) × V m) × Arms m

def atSite (D : Circuit n (m+1)) (w : Vars n m) :=
  Cone.sites D w.1.1 (Cone.shiftCut D w.1.1 w.2) w.1.2

theorem correctCuts_cont (hn : 3 ≤ n) (D : Circuit n (m+1)) (s : Arms m) :
    ContinuousAt (fun w : Vars n m => Cone.shiftCut D w.1.1 w.2) (0,s) := by
  have h : ContinuousAt (lengths D) 0 :=
    continuousAt_pi.mpr (fun i => ((D.legs i).smooth hn).continuousAt)
  have hc : ContinuousAt (fun w : Vars n m => lengths D w.1.1) (0,s) :=
    h.comp_of_eq (f:=fun w : Vars n m => w.1.1) (x:=(0,s)) (by fun_prop) rfl
  apply continuousAt_pi.mpr
  intro i
  have hh : Continuous (fun l : Arms m => axes l 0 0 i) := by
    unfold axes
    exact continuous_const.add (continuous_finsetSum _ fun j _ => by
      by_cases h : j.val < i.val <;> simp only [h,↓reduceIte] <;> fun_prop)
  exact (show ContinuousAt (fun w : Vars n m => w.2 i) (0,s) by fun_prop).add
    ((hh.continuousAt.comp hc).sub continuousAt_const)

theorem atSite_cont (hn : 3 ≤ n) (D : Circuit n (m+1)) (s : Arms m) (i : Fin (m+1)) :
    ContinuousAt (fun w => atSite D w i) (0,s) := by
  have hz : ContinuousAt (fun w : Vars n m => w.1.1) (0,s) := by fun_prop
  have hp (j : Fin n) : ContinuousAt (fun w : Vars n m => point j w.1.1) (0,s) :=
    (point_smooth j).continuousAt.comp_of_eq hz rfl
  have hr : ContinuousAt (fun w : Vars n m => Cone.departRay (D.legs i) w.1.1) (0,s) :=
    ((unfolded_smooth hn _ _).continuousAt.comp_of_eq hz rfl).sub (hp _)
  have hnz : ‖Cone.departRay (D.legs i) (0:space n)‖ ≠ 0 := (D.length_pos i).ne'
  have ht : ContinuousAt (fun w : Vars n m =>
      cuts (Cone.shiftCut D w.1.1 w.2) w.1.2 i) (0,s) :=
    (continuousAt_pi.mp (correctCuts_cont hn D s) i).add
      ((left_smooth i).continuous.continuousAt.comp (f:=fun w : Vars n m => w.1.2) (by fun_prop))
  have hy : ContinuousAt (fun w : Vars n m => heights w.1.2 i) (0,s) :=
    (heights_smooth i).continuous.continuousAt.comp (f:=fun w : Vars n m => w.1.2) (by fun_prop)
  exact (hp _).add (((ht.div hr.norm hnz).smul hr).add
    ((hy.div hr.norm hnz).smul (J.continuous_of_finiteDimensional.continuousAt.comp hr)))

lemma unroll_cont (hn : 3 ≤ n) (s : Arms m)
    (f : Vars n m → Plane) (hf : ContinuousAt f (0,s)) (w : List (Fin n)) :
    ContinuousAt (fun u => Cone.unfoldPoint u.1.1 w (f u)) (0,s) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    have hz : ContinuousAt (fun u : Vars n m => u.1.1) (0,s) := by fun_prop
    have hp (j : Fin n) : ContinuousAt (fun u : Vars n m => point j u.1.1) (0,s) :=
      (point_smooth j).continuousAt.comp_of_eq hz rfl
    have hu : ContinuousAt (fun u : Vars n m => movedSide i u.1.1) (0,s) :=
      (hp (i+1)).sub (hp i)
    have hv := ih.sub (hp i)
    have hd : ‖movedSide i 0‖^2 ≠ 0 := by rw [movedSide_zero,side_unit hn];norm_num
    exact ((hp i).add ((((continuousAt_const (y:=(2:ℝ))).mul
      (hu.inner hv)).div (hu.norm.pow 2) hd).smul hu)).sub hv

lemma backward_cont (hn : 3 ≤ n) (D : Circuit n (m+1)) (s : Arms m) (i : Fin (m+1)) :
    ContinuousAt (fun w : Vars n m => backPoint D w.1.1 (atSite D w) i) (0,s) :=
  unroll_cont hn s _ (atSite_cont hn D s (i-1)) (D.legs (i-1)).word.reverse

lemma in_cone (hn : 3 ≤ n) (s : Arms m)
    {f : Vars n m → Plane} (hf : ContinuousAt f (0,s)) (j : Fin n)
    (h : line (displaced (0:space n)) j (f (0,s)) < 1) :
    ∀ᶠ w in 𝓝 ((0,s) : Vars n m), line (displaced w.1.1) j (f w) < 1 := by
  have he : ContinuousAt (fun w : Vars n m => line (displaced w.1.1) j (f w)) (0,s) :=
    (line_point_cont hn j (f (0,s))).comp_of_eq
      (f:=fun w : Vars n m => (w.1.1,f w))
      ((show ContinuousAt (fun w : Vars n m => w.1.1) (0,s) by fun_prop).prodMk_nhds hf) rfl
  exact he.eventually (gt_mem_nhds h)

end Polygon.Transfer.NormalForm.Sectors
