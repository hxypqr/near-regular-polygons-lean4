import Polygon.OrbitCylinderTurns
import Polygon.OrbitCylinderSums

/-! # Polynomial projection of the first variation in the side cylinder -/
noncomputable section
namespace Polygon.Mirror.Cylinder
open Finset Real Module
variable {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Edges n E) (x : E) (j : ZMod n)

/-- Sum of dot products against the displacement. The two axes have
directions 0 and -2θ. The angular term in each dot product comes from
turning the corresponding unit vector counterclockwise. -/
def projection (θ : ℝ) (l : ℕ) :=
  (∑ k ∈ range (l+1),
    ((1 + l*(1+cos (2*θ))) * D.length (j+2*(k:ZMod n)) x -
    (l*sin (2*θ)) * turned (fun i => D.direction i x) j (2*k))) +
  ∑ k ∈ range l,
    ((cos (2*θ) + l*(1+cos (2*θ))) * D.length (j+1+2*(k:ZMod n)) x +
    (((l:ℝ)+1)*sin (2*θ)) * turned (fun i => D.direction i x) j (2*k+1))

def quadratic (θ l : ℝ) :=
  (1+l*(1+cos (2*θ))) * D.length j x +
  l*(1+cos (2*θ))*(1+2*l)*D.mean x +
  l*(1-cos (2*θ))*D.alternatingPart j x -
  l*sin (2*θ)*D.multiplier j x

theorem projection_eq (θ : ℝ) {l : ℕ} (hl : n ∣ l) :
    projection D x j θ l = quadratic D x j θ l := by
  unfold projection
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    even_lengths D x j hl, odd_lengths D x j hl, even_turns _ j l hl, odd_turns _ j l hl]
  have hm : D.multiplier j x = angular (fun i => D.direction i x) j := rfl
  rw [quadratic, hm]
  ring

end Polygon.Mirror.Cylinder

