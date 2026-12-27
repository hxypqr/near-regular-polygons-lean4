import Polygon.OrbitSpatialTerminalPair
import Polygon.OrbitRouteFollowBound

/-! # Propagating local L² errors across a finite masked wave product

The first operator of a list acts last. No bound on the chosen intermediate
vectors is required. The start may already carry an error. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Hexagon.Packet.Spectral ContinuousLinearMap Angular

inductive Trial (ε : ℝ) : List Op → Ambient → Ambient → Prop
  | start {x y : Ambient} (h : ‖y - x‖ ≤ ε) : Trial ε [] x y
  | step {x y z : Ambient} {l : List Op} {A : Op} (prev : Trial ε l x y)
      (h : ‖z - A y‖ ≤ ε) : Trial ε (A :: l) x z

namespace Trial
variable {ε M : ℝ} {x y : Ambient} {l : List Op}

lemma one_step {z : Ambient} {A : Op} {δ : ℝ}
    (hm : 0 ≤ M) (ha : ‖A‖ ≤ M) (hy : ‖y - x‖ ≤ δ) (hz : ‖z - A y‖ ≤ ε) :
    ‖z - A x‖ ≤ ε + M * δ := by
  rw [← sub_add_sub_cancel z (A y) (A x),← map_sub]
  exact (norm_add_le _ _).trans (add_le_add hz ((A.le_opNorm _).trans
    (mul_le_mul ha hy (norm_nonneg _) hm)))

theorem error (he : 0 ≤ ε) (hm : 0 ≤ M) (H : Trial ε l x y)
    (hb : ∀ A ∈ l, ‖A‖ ≤ M) : ‖y - l.prod x‖ ≤ (M+1)^l.length*ε := by
  induction H with
  | start h => simpa using h
  | @step x y z l A prev h ih =>
    rw [List.prod_cons,List.length_cons,pow_succ]
    refine (one_step hm (hb A (by simp)) (ih (fun a ha => hb a (by simp [ha]))) h).trans ?_
    have hn := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ M+1 by linarith)
      (n:=l.length)) he
    linarith

theorem terminal (he : 0 ≤ ε) (hm : 0 ≤ M) (H : Trial ε l x y)
    (hb : ∀ A ∈ l, ‖A‖ ≤ M) {B : Op} (hB : ‖B‖ ≤ M)
    (hy : ‖B y‖ ≤ ε) {n : ℕ} (hn : l.length+1 ≤ n) :
    ‖(B*l.prod) x‖ ≤ (M+1)^n*ε := by
  have hu : Trial ε (B :: l) x 0 := H.step (by simpa using hy)
  have hh := hu.error he hm (by simpa using And.intro hB hb)
  simpa using hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1 ≤ M+1 by linarith) (show (B::l).length ≤ n from hn)) he)

end Trial
end Polygon.Transfer.NormalForm.Sectors
