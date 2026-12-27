import Polygon.OrbitArmInterceptPose
import Polygon.OrbitArmMargin

/-! # Strict crossings calculated from the directed midpoint -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
local notation "det" => Polygon.Selection.wedge
variable {n h : ℕ} {e b : Plane} {S o l X T Z : ℝ}

lemma det_loc (he : ‖e‖ = 1) (S l X T Z : ℝ) :
    det (ray e S l X) (loc b e S T Z - b) = -X*S*(T-l*Z) := by
  have hh (x y : Plane) : det x y = inner ℝ (J x) y :=
    (Polygon.Selection.inner_turn x y).symm
  have hz : inner ℝ e (J e) = 0 := by rw [real_inner_comm,J_inner_self]
  rw [hh,ray,loc,add_sub_right_comm,add_sub_cancel_left]
  simp only [map_smul,map_add,J_sq,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    inner_neg_left,real_inner_self_eq_norm_sq,J_norm,J_inner_self,hz,he]
  ring

variable [NeZero n] {p : List (Fin n)} {i : Fin n}

lemma Pose.ends (hn : 5 ≤ n) (a : Pose b e S p i h o T Z) :
    let M := loc b e S (T+C n*w n h/2) (Z+w n h/2)
    let v := co n h • e + (o*w n h) • J e
    develop p (vertex n i) = M - (1/2:ℝ) • v ∧
    develop p (vertex n (i+1)) = M + (1/2:ℝ) • v := by
  have h₁ : vertex n i - mid i = - (1/2:ℝ) • OrbitMark.side i := by
    unfold mid normal OrbitMark.side
    module
  have h₂ : vertex n (i+1) - mid i = (1/2:ℝ) • OrbitMark.side i := by
    unfold mid normal OrbitMark.side
    module
  have hl := frame_diff hn p (vertex n i) (mid i)
  have hr := frame_diff hn p (vertex n (i+1)) (mid i)
  rw [h₁,map_smul,a.heading,a.position,turn_parity e a.orientation] at hl
  rw [h₂,map_smul,a.heading,a.position,turn_parity e a.orientation] at hr
  dsimp only [co,w] at hl hr ⊢
  rw [sub_eq_iff_eq_add.mp hl,sub_eq_iff_eq_add.mp hr]
  constructor <;> module

lemma Pose.cross (hn : 5 ≤ n) (a : Pose b e S p i h o T Z)
    (he : ‖e‖ = 1) (hS : S = 1 ∨ S = -1) (hX : 0 < X)
    (h₁ : 0 < T - l*Z + (C n*w n h - S*o*co n h)/2)
    (h₂ : T - l*Z + (C n*w n h + S*o*co n h)/2 - l*w n h < 0) :
    Billiard.Crosses b (ray e S l X) p i := by
  obtain ⟨hl,hr⟩ := a.ends hn
  have h₃ : develop p (vertex n i) =
      loc b e S (T+C n*w n h/2 - co n h/2) (Z+w n h/2-S*o*w n h/2) := by
    rw [hl]
    unfold loc
    rcases hS with rfl|rfl <;> module
  have h₄ : develop p (vertex n (i+1)) =
      loc b e S (T+C n*w n h/2 + co n h/2) (Z+w n h/2+S*o*w n h/2) := by
    rw [hr]
    unfold loc
    rcases hS with rfl|rfl <;> module
  unfold Billiard.Crosses
  rw [h₃,h₄,det_loc he,det_loc he,← show parity p = (-1:ℝ)^p.length from rfl,a.sign]
  have ho := a.orientation
  rcases hS with rfl|rfl <;> rcases ho with rfl|rfl <;>
    constructor <;> linarith only [mul_pos hX h₁,mul_neg_of_pos_of_neg hX h₂]

structure Track (b e : Plane) (S l X : ℝ) (p : List (Fin n)) (i : Fin n) (h : ℕ)
    (o T Z : ℝ) : Prop extends Pose b e S p i h o T Z where
  unit : ‖e‖ = 1
  direction : S = 1 ∨ S = -1
  positive : 0 < X
  cuts : Billiard.Intercepts b (ray e S l X) p

end Polygon.Transfer.Shear.Core.Arms
