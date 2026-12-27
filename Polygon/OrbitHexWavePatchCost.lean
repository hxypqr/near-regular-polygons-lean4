import Polygon.OrbitHexWavePatchYoung
import Polygon.OrbitHexWavePatchDuhamel

/-! The discrepancy for a finite wave is small when the transition
layer is beyond the distance travelled. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical Spectral Set
open scoped RealInnerProductSpace

structure Layer (χ φ : Plane → ℝ) (d : ℝ) : Prop where
  smooth : Trials.Smooth φ
  slope : ∀ p, ‖fderiv ℝ φ p‖ ≤ 1
  far : ∀ p, Polygon.Strict.grad χ p ≠ 0 → d ≤ φ p

variable {K Q : Body} {χ φ : Plane → ℝ} {d T : ℝ} (B : Multiplier χ)
    (S : Shared K Q χ) (P : Layer χ φ d)

lemma alpha_beta {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : d ≤ x) :
    1 ≤ exp (-(a*(d+T))) * exp (2*a*x) * exp (a*(T-d)) := by
  rw [← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left hx ha]

lemma alpha_factor {a s : ℝ} (ha : 0 ≤ a) (hs : s ≤ T) :
    exp (-(a*(d+T))) * exp ((2*a+1)*s) ≤ exp (a*(T-d)) * exp T := by
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*a+1 by positivity)]

include S P in
theorem small {u v w : ℝ → H K} (W : Solution u v w) (hu : u 0 = 0)
    (ht : 0 ≤ T) (i : ℕ) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hg : ∀ p, ‖Polygon.Strict.grad χ p‖ ≤ L) (A : Multiplier (weight φ (2*a))) :
    |form B (embed K (v T)) i Q - cos (T*speed Q i) * form B (embed K (v 0)) i Q| ≤
      L * (exp (a*(T-d)) * (exp T * mass A (embed K (v 0)) + size (b Q i))) * T := by
  have hw (x : Plane) : 0 < 1 + weight φ (2*a) x := by rw [weight_eq];positivity
  have hw' (x : Plane) := (hw x).le
  have ha' : 0 ≤ 2*a := by positivity
  have hm := mass_nonneg A hw' (embed K (v 0))
  apply duhamel B S W ht hu i
  intro s hs
  have hx (p : Plane) (hp : Polygon.Strict.grad χ p ≠ 0) :
      1 ≤ exp (-(a*(d+T))) * (1 + weight φ (2*a) p) * exp (a*(T-d)) := by
    rw [weight_eq]
    exact alpha_beta ha (P.far p hp)

  have hco := cost B A (Real.exp_pos _) (Real.exp_pos _).le hL hw hg hx (u s) (b Q i)
  have hgr := growth A (weight_smooth P.smooth (2*a)) W ha' hw'
    (weight_deriv P.smooth P.slope ha') hu hs.1
  refine hco.trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [mul_add (exp (a*(T-d)))]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left hgr (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (alpha_factor ha hs.2) hm

include S P in
theorem small_finite (ht : 0 ≤ T) (i : ℕ) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hg : ∀ p, ‖Polygon.Strict.grad χ p‖ ≤ L) (A : Multiplier (weight φ (2*a)))
    (z : ℕ → ℝ) (s : Finset ℕ) :
    |form B (cosine K z s T) i Q - cos (T*speed Q i) * form B (cosine K z s 0) i Q| ≤
      L * (exp (a*(T-d)) * (exp T * mass A (cosine K z s 0) + size (b Q i))) * T := by
  simpa only [velocity_embed] using
    small B S P (solution K z s) (displacement_zero K z s) ht i ha hL hg A

end Polygon.Hexagon.Packet.Energy.Patch
