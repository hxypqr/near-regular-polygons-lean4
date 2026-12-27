import Polygon.OrbitHexWaveConeFront
import Polygon.OrbitHexWaveWindow

/-! The cone jumps are attached to actual adjacent legs, with the
incoming radius taken from the preceding leg. Cyclic reindexing
produces the principal density used by the stationary phase calculation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real MeasureTheory Set Filter Topology Metric Transfer Finset

variable {n k : ℕ} [NeZero n] [NeZero k] (D : Circuit n k)

def inbound (s : Fin k → ℝ) (i : Fin k) := (D.legs (i-1)).length 0 - s (i-1)

def product (s : Fin k → ℝ) (η : Fin k → Bool) (u : ℝ) :=
  (-1:ℝ)^(D.hits + ∑ i, (η i).toNat) *
    ∏ i, 2 * coefficient n (D.angle i (η i)) (s i) (inbound D s i) u

lemma separation (i : Fin k) (b : Bool) :
    cos (π^2/wedge n) ≠ cos (π*D.angle i b/wedge n) := by
  cases b
  · exact (D.strict i).same
  · exact (D.strict i).opposite

lemma inbound_pos {s : Fin k → ℝ} (hs : D.Cuts s) (i : Fin k) :
    0 < inbound D s i := sub_pos.mpr (hs (i-1)).2

lemma product_limit (hn : 5 ≤ n) {s : Fin k → ℝ} (hs : D.Cuts s) (η : Fin k → Bool) :
    Tendsto (product D s η) (𝓝[>] (0:ℝ)) (𝓝 (product D s η 0)) := by
  refine tendsto_const_nhds.mul (tendsto_finsetProd _ (fun i _ => ?_))
  have hd := separation D i (η i)
  rw [coefficient_zero hn hd (hs i).1 (inbound_pos D hs i)]
  exact tendsto_const_nhds.mul (jump hn hd (hs i).1 (inbound_pos D hs i))

theorem product_zero (hn : 5 ≤ n) {s : Fin k → ℝ} (hs : D.Cuts s) (η : Fin k → Bool) :
    product D s η 0 = (-1:ℝ)^(D.hits + ∑ i, (η i).toNat) *
      ∏ i, cone n (D.angle i (η i)) / √(s i * ((D.legs i).length 0 - s i)) := by
  have hi (i : Fin k) :
      2 * coefficient n (D.angle i (η i)) (s i) (inbound D s i) 0 =
      cone n (D.angle i (η i)) / (√(s i) * √(inbound D s i)) := by
    rw [coefficient_zero hn (separation D i (η i)) (hs i).1 (inbound_pos D hs i),
      sqrt_mul (hs i).1.le]
    ring
  have he : (∏ i, √(inbound D s i)) = ∏ i, √((D.legs i).length 0 - s i) :=
    Equiv.prod_comp (Equiv.subRight (1:Fin k)) (fun i => √((D.legs i).length 0 - s i))
  simp only [product,hi,prod_div_distrib,prod_mul_distrib,he,fun i => sqrt_mul (hs i).1.le]

theorem principal (hn : 5 ≤ n) {s : Fin k → ℝ} (hs : D.Cuts s) (η : Fin k → Bool) (ρ : ℝ) :
    product D s η 0 / √|(D.normalHessian s ρ).det| = D.principal s η ρ := by
  rw [product_zero D hn hs,Circuit.principal]
  ring

theorem stationary_sum (hn : 5 ≤ n) {s : Fin k → ℝ} (hs : D.Cuts s)
    (C : Cutoff) (ρ : ℝ) :
    C.chi k ρ * ∑ η, product D s η 0 / √|(D.normalHessian s ρ).det| =
      D.W * C.band.weight ρ := by
  simp only [principal D hn hs,D.principal_eq hs C]

theorem unscaled (D : Circuit 6 3) {s : Quadratic.Arms} (hs : D.Cuts s)
    (η : Fin 3 → Bool) : product D s η 0 = Quadratic.unscaled D s η :=
  product_zero D (by decide) hs η

end Polygon.Hexagon.Packet.Front
