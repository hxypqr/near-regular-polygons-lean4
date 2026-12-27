import Polygon.OrbitWordStationary

/-! # Removing the basepoint partition

Each active patch uses an interior cut on each leg. After transverse
cancellation its contribution is constant in the original basepoint.
A partition on a full primitive period thus supplies one factor of L.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset MeasureTheory

variable {n r : ℕ} [NeZero n] [NeZero r]

namespace Circuit

structure Cover (C : Circuit n r) (L : ℝ) where
  count : ℕ
  weight : Fin count → ℝ → ℝ
  cut : Fin count → ℝ → Fin r → ℝ
  unity : ∀ t ∈ Set.Icc (0:ℝ) L, ∑ i, weight i t = 1
  active : ∀ i t, t ∈ Set.Icc (0:ℝ) L → weight i t ≠ 0 → C.Cuts (cut i t)

namespace Cover
variable {C : Circuit n r} {L : ℝ} (P : C.Cover L)

def contribution (b : Cutoff) (d : ℕ) (v : ℝ) :=
  ∫ t in (0:ℝ)..L, ∑ i, P.weight i t * C.stationary b d (P.cut i t) v

theorem contribution_eq (hL : 0 < L) (b : Cutoff) (d : ℕ) (v : ℝ) :
    P.contribution b d v = L * (C.W * b.band.profile d 0 v) := by
  have h : ∀ t ∈ Set.uIcc (0:ℝ) L, (∑ i, P.weight i t * C.stationary b d (P.cut i t) v) =
      C.W * b.band.profile d 0 v := by
    rw [Set.uIcc_of_le hL.le]
    intro t ht
    calc
      _ = ∑ i, P.weight i t * (C.W * b.band.profile d 0 v) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : P.weight i t = 0
        · rw [hi,zero_mul,zero_mul]
        rw [C.stationary_eq b d (P.active i t ht hi)]
      _ = _ := by rw [← sum_mul,P.unity t ht,one_mul]
  unfold contribution
  rw [intervalIntegral.integral_congr (g := fun _ => C.W * b.band.profile d 0 v) h]
  simp [intervalIntegral.integral_const]
  ring

end Cover
end Circuit

/-- The modulus and phase that remove the common scalar
(2π)^(r/2−1) exp(i rπ/4) L in the order-d real trace. -/
def normalize (r : ℕ) (L : ℝ) := ((2*π)^((r:ℝ)/2-1) * L)⁻¹
def correction (r : ℕ) := -(r:ℝ) * π/4

structure CircuitFamily (n r k : ℕ) [NeZero n] [NeZero r] where
  order : 3 ≤ r
  L : ℝ
  pos : 0 < L
  circuits : Fin k → Circuit n r
  common : ∀ i, totalLength (circuits i).legs 0 = L
  cover : ∀ i, (circuits i).Cover L

namespace CircuitFamily

variable {k : ℕ} (B : CircuitFamily n r k)

def leading (b : Cutoff) (d : ℕ) (x : OrbitMark.space n) (h s : ℝ) :=
  B.L⁻¹ * ∑ i, (B.cover i).contribution b d
    ((totalLength (B.circuits i).legs (h • s • x) - B.L)/h)

theorem leading_eq (b : Cutoff) (d : ℕ) (x : OrbitMark.space n) :
    B.leading b d x = travelling b.band d (fun i => (B.circuits i).W)
      (fun i => totalLength (B.circuits i).legs) B.L x := by
  funext h s
  rw [leading,mul_sum,travelling]
  exact sum_congr rfl fun i _ => by
    rw [(B.cover i).contribution_eq B.pos,inv_mul_cancel_left₀ B.pos.ne']

end CircuitFamily
end Transfer
end Polygon
