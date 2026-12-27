import Polygon.OrbitSmoothPaths
import Polygon.OrbitEdgeFirst

/-! # Concrete unfolded lengths

A finite reflection word unfolds its terminal vertex in the moving
polygon. Nonzero reference legs give the derivatives and regularity
needed by the localized trace formula, directly on the marked slice. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset OrbitMark
open scoped ContDiff

variable {n k : ℕ} [NeZero n]

def point (i : Fin n) (x : space n) := vertex n i + read i x

def reflectSide (i : Fin n) (x : space n) (p : Plane) :=
  point i x + (2 * inner ℝ (movedSide i x) (p - point i x) / ‖movedSide i x‖^2) •
    movedSide i x - (p - point i x)

def unfolded (j : Fin n) : List (Fin n) → space n → Plane
  | [] => point j
  | i :: w => fun x => reflectSide i x (unfolded j w x)

omit [NeZero n] in
lemma point_smooth (i : Fin n) : ContDiffAt ℝ 2 (point i) 0 :=
  contDiffAt_const.add (read i).contDiff.contDiffAt

lemma unfolded_smooth (hn : 3 ≤ n) (j : Fin n) (w : List (Fin n)) :
    ContDiffAt ℝ 2 (unfolded j w) 0 := by
  induction w with
  | nil => exact point_smooth j
  | cons i w ih =>
    have hs : ContDiffAt ℝ 2 (movedSide i) 0 := by
      rw [funext (movedSide_eq i)]
      exact contDiffAt_const.add (delta i).contDiff.contDiffAt
    have hv := ih.sub (point_smooth i)
    have hq := (contDiffAt_const (c := (2:ℝ))).mul (hs.inner ℝ hv)
    have hd : ‖movedSide i 0‖^2 ≠ 0 := by rw [movedSide_zero,side_unit hn];norm_num
    exact ((point_smooth i).add ((hq.div (hs.norm_sq ℝ) hd).smul hs)).sub hv

structure Leg (n : ℕ) [NeZero n] where
  start : Fin n
  finish : Fin n
  word : List (Fin n)
  nonzero : unfolded finish word 0 ≠ point start 0

def Leg.length (p : Leg n) (x : space n) :=
  ‖unfolded p.finish p.word x - point p.start x‖

lemma Leg.smooth (p : Leg n) (hn : 3 ≤ n) : ContDiffAt ℝ 2 p.length 0 :=
  ((unfolded_smooth hn p.finish p.word).sub (point_smooth p.start)).norm ℝ
    (sub_ne_zero.mpr p.nonzero)

def totalLength (w : Fin k → Leg n) (x : space n) := ∑ i, (w i).length x

lemma total_smooth (hn : 3 ≤ n) (w : Fin k → Leg n) :
    ContDiffAt ℝ 2 (totalLength w) 0 :=
  ContDiffAt.sum (fun i _ => (w i).smooth hn)

def Paths.ofLegs (hn : 3 ≤ n) {r : ℕ} (w : Fin k → Fin r → Leg n)
    (W : Fin k → ℝ) (L : ℝ) (he : ∀ i, totalLength (w i) 0 = L) : Paths n k where
  L := L
  r := r
  length i := totalLength (w i)
  W := W
  variation i := (fderiv ℝ (totalLength (w i)) 0).toLinearMap
  reference := he
  regular i x := by
    have h₁ : ContDiffAt ℝ 2 (totalLength (w i)) ((0:ℝ) • x) := by
      rw [zero_smul]; exact total_smooth hn (w i)
    have h₂ := h₁.comp 0 (show ContDiffAt ℝ 2 (fun t : ℝ => t • x) 0 by fun_prop)
    exact h₂
  first i x := by
    have hd := ((total_smooth hn (w i)).differentiableAt (by norm_num)).hasFDerivAt
    have hx := (hasDerivAt_id' (0:ℝ)).smul_const x
    have hd' : HasFDerivAt (totalLength (w i)) (fderiv ℝ (totalLength (w i)) 0)
        ((0:ℝ) • x) := by rw [zero_smul]; exact hd
    have h := hd'.comp_hasDerivAt 0 hx
    rw [one_smul] at h
    exact h

end Transfer
end Polygon
