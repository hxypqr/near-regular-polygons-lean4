import Polygon.OrbitArmExplicit
import Polygon.OrbitArmLarge
import Polygon.OrbitArmSmall
import Polygon.OrbitArmSideGates

/-! # Parity and index at the exit from each row -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
open scoped Fin.CommRing
variable {n m : ℕ} [NeZero n]

structure Cycle (n m : ℕ) [NeZero n] : Prop where
  length : 2 ≤ m
  even : (-1:ℝ)^m = 1
  aligned : (m:Fin n) = 0

theorem cycle (hn : 5 ≤ n) {a : ℕ} (ha : 0 < a) : Cycle n (4*n*a) := by
  constructor
  · nlinarith
  · rw [show 4*n*a = 2*(2*n*a) by ring,pow_mul]
    norm_num
  · simp

lemma Cycle.short (h : Cycle n m) : (-1:ℝ)^(m-1) = -1 := by
  have he := h.even
  rw [← Nat.sub_add_cancel (show 1 ≤ m by have := h.length;omega),pow_succ] at he
  linarith

lemma Cycle.two (h : Cycle n m) : (-1:ℝ)^(m-1-1) = 1 := by
  have he := h.short
  have hm : 1 ≤ m-1 := by have := h.length;omega
  rw [← Nat.sub_add_cancel hm,pow_succ] at he
  linarith

lemma Cycle.fin_short (h : Cycle n m) : ((m-1:ℕ):Fin n) = -1 := by
  rw [Nat.cast_sub (show 1 ≤ m by have := h.length;omega),Nat.cast_one,h.aligned,zero_sub]

lemma Cycle.fin_two (h : Cycle n m) : ((m-1-1:ℕ):Fin n) = -2 := by
  rw [Nat.cast_sub (show 1 ≤ m-1 by have := h.length;omega),h.fin_short,Nat.cast_one]
  ring

lemma Cycle.five (h : Cycle n m) :
    let r := if n = 5 then 1 else m-1
    (-1:ℝ)^r = -1 ∧ (-1:ℝ)^(r-1) = 1 ∧ ((r-1:ℕ):Fin n)*5 = -10 := by
  dsimp only
  split
  next he =>
    subst n
    have hz : (5 : Fin 5) = 0 := by simpa only [Nat.cast_ofNat] using cast_period 5
    norm_num
    linear_combination 2 * hz
  next =>
    rw [h.short,h.two,h.fin_two]
    exact ⟨rfl,rfl,by ring⟩

end Polygon.Transfer.Shear.Core.Arms
