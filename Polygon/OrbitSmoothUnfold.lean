import Polygon.OrbitSmoothFormula
import Polygon.OrbitSmoothLegs

/-! # Applying the trace criterion to literal words of side reflections -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset OrbitMark OrbitFactor
open scoped ContDiff

variable {n k r d : ℕ} [NeZero n] {R : Body}

theorem reflection_frame (i : Fin n) {x : space n} (he : movedSide i x ≠ 0)
    (p : Plane) (hp : inner ℝ (movedSide i x) p = 0) (s : ℝ) :
    reflectSide i x (point i x + s • movedSide i x + p) =
      point i x + s • movedSide i x - p := by
  have h : ‖movedSide i x‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr he)
  rw [reflectSide,show point i x + s • movedSide i x + p - point i x =
    s • movedSide i x + p by abel,inner_add_right,real_inner_smul_right,hp,
    add_zero,real_inner_self_eq_norm_sq,
    show 2 * (s * ‖movedSide i x‖^2) / ‖movedSide i x‖^2 = 2 * s by field_simp]
  module

theorem Process.of_legs (hn : 3 ≤ n) (hR : Regular n R)
    (w : Fin k → Fin r → Leg n) (W : Fin k → ℝ) (L : ℝ)
    (he : ∀ i, totalLength (w i) 0 = L) (C : Cutoff) (amp phase : ℝ)
    (hs : ∀ x, Wave.Small (fun h =>
      C.trace hn hR r d L amp phase h ∘ Wave.line x -
        travelling C.band d W (fun i => totalLength (w i)) L x h))
    (hl : ∀ x, Wave.Loss (5+(r:ℝ)/2)
      (fun h => C.trace hn hR r d L amp phase h ∘ Wave.line x)) :
    Process hn hR d (Wave.moment W
      (fun i => (fderiv ℝ (totalLength (w i)) 0).toLinearMap) d) :=
  .cycle (Paths.ofLegs hn w W L he) ⟨C,amp,phase,hs,hl⟩

end Transfer
end Polygon
