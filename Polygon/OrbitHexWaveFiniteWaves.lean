import Polygon.OrbitHexWaveFlux

/-! Finite spectral solutions of the wave equation with zero initial
displacement and arbitrary initial velocity in the eigenbasis span. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical Spectral Finset
open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable (K : Body) (a : ℕ → ℝ) (s : Finset ℕ)

def displacement (t : ℝ) := ∑ i ∈ s, (sin (t * speed K i) * a i) • b K i
def velocity (t : ℝ) := ∑ i ∈ s, (cos (t * speed K i) * a i * speed K i) • b K i
def accel (t : ℝ) := ∑ i ∈ s, (-(sin (t * speed K i) * a i * eigen K i)) • b K i
def cosine (t : ℝ) := ∑ i ∈ s, (cos (t * speed K i) * a i) • Tail.Physical.e K i

lemma displacement_zero : displacement K a s 0 = 0 := by simp [displacement]

lemma velocity_embed (t : ℝ) : embed K (velocity K a s t) = cosine K a s t := by
  simp only [velocity,cosine,map_sum,map_smul,Tail.Physical.e,smul_smul,speed]

private lemma sum_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ℕ) (z : ℕ → E) (c : ℕ → ℝ → ℝ) (d : ℕ → ℝ)
    (t : ℝ) (h : ∀ i, HasDerivAt (c i) (d i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, c i x • z i) (∑ i ∈ s, d i • z i) t :=
  HasDerivAt.fun_sum fun i _ => (h i).smul_const _

private lemma sum_dot {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ℕ) (z : ℕ → E) (c : ℕ → ℝ) (u : E) :
    ⟪∑ i ∈ s, c i • z i,u⟫ = ∑ i ∈ s, c i * ⟪z i,u⟫ := by
  simp only [sum_inner,real_inner_smul_left]

theorem solution : Solution (displacement K a s) (velocity K a s) (accel K a s) where
  velocity t := by
    refine @sum_deriv (H K) _ (domain K K).normedSpace s (b K)
      (fun i x => sin (x * speed K i) * a i)
      (fun i => cos (t * speed K i) * a i * speed K i) t ?_
    intro i
    convert (((hasDerivAt_id' t).mul_const (speed K i)).sin).mul_const (a i) using 1 <;>
      first | rfl | ring
  acceleration t := by
    refine @sum_deriv (H K) _ (domain K K).normedSpace s (b K)
      (fun i x => cos (x * speed K i) * a i * speed K i)
      (fun i => -(sin (t * speed K i) * a i * eigen K i)) t ?_
    intro i
    convert ((((hasDerivAt_id' t).mul_const (speed K i)).cos).mul_const
      (a i)).mul_const (speed K i) using 1 <;> first | rfl | skip
    have he : speed K i ^ 2 = eigen K i := sq_sqrt (eigen_nonneg _ _)
    linear_combination (sin (t * speed K i) * a i) * he
  equation t z := by
    have hu := @sum_dot (H K) _ (domain K K).innerProductSpace s (b K)
      (fun i => sin (t * speed K i) * a i) z
    rw [displacement,hu]
    simp only [accel,map_sum,map_smul,sum_inner,real_inner_smul_left,
      Tail.Physical.weak]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    ring

variable {f : Plane → ℝ} (B : Multiplier f)

theorem cosine_bound (hf : Trials.Smooth f) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hw : ∀ x, 0 ≤ 1+f x) (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ w₀ * (1+f x))
    {t : ℝ} (ht : 0 ≤ t) :
    mass B (cosine K a s t) ≤ Real.exp (w₀*t) * mass B (cosine K a s 0) := by
  simp only [← velocity_embed]
  exact velocity_growth B hf (solution K a s) hw₀ hw hd (displacement_zero K a s) ht

end Polygon.Hexagon.Packet.Energy
