import Polygon.OrbitWordParamSchedule

/-! # Local substitution before summing over all spatial paths -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Spectral
attribute [local instance] Hexagon.Packet.Spectral.pathFinite

/-- Each short step can have an independent local propagator on each spatial piece. -/
abbrev LocalStep (K : Body) := (a : Step) → Fin a.count → Operators (Mass K)

namespace LocalStep

variable {K : Body}

def exactStep (K : Body) : LocalStep K :=
  fun a i => Hexagon.Packet.Spectral.U K a.dt * (a.cuts.mask i).op K

def factors (A : LocalStep K) : (l : List Step) → Hexagon.Packet.Spectral.Paths l → Operators (Mass K)
  | [],_ => 1
  | a :: l,(i,p) => A a i * factors A l p

def recombine (A : LocalStep K) (a : Step) := ∑ i, A a i

def product (A : LocalStep K) (l : List Step) := (l.map (recombine A)).prod

lemma resolution (A : LocalStep K) (l : List Step) :
    ∑ p : Hexagon.Packet.Spectral.Paths l, factors A l p = product A l := by
  induction l with
  | nil => change (∑ _ : Unit, (1 : Operators (Mass K))) = 1; simp
  | cons a l ih =>
    change (∑ p : Fin a.count × Hexagon.Packet.Spectral.Paths l, A a p.1 * factors A l p.2) =
      (∑ i, A a i) * product A l
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,ih,← sum_mul]

lemma recombine_exact (K : Body) (a : Step) : recombine (exactStep K) a = Hexagon.Packet.Spectral.U K a.dt := by
  unfold recombine exactStep
  rw [← mul_sum,a.cuts.sum,mul_one]

def cost (A : LocalStep K) (a : Step) := ‖Hexagon.Packet.Spectral.U K a.dt - recombine A a‖

def total (A : LocalStep K) (l : List Step) := (l.map (cost A)).sum

lemma cost_le (A : LocalStep K) (a : Step) :
    cost A a ≤ ∑ i, ‖exactStep K a i - A a i‖ := by
  rw [cost,← recombine_exact K a,recombine,recombine,← sum_sub_distrib]
  exact norm_sum_le univ (fun i => exactStep K a i - A a i)

lemma total_nonneg (A : LocalStep K) (l : List Step) : 0 ≤ total A l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (norm_nonneg (Hexagon.Packet.Spectral.U K a.dt - recombine A a)) ih

lemma recombine_bound (A : LocalStep K) (a : Step) :
    ‖recombine A a‖ ≤ Real.exp (cost A a) := by
  refine (norm_le_norm_sub_add (recombine A a) (Hexagon.Packet.Spectral.U K a.dt)).trans ?_
  rw [norm_sub_rev]
  exact (add_le_add le_rfl (U_bound K _)).trans (Real.add_one_le_exp _)

/-- The number of paths never enters the cumulative bound. -/
theorem cumulative (A : LocalStep K) (l : List Step) :
    ‖Hexagon.Packet.Spectral.U K (time l) - product A l‖ ≤ Real.exp (total A l) - 1 := by
  induction l with
  | nil =>
    change ‖Hexagon.Packet.Spectral.U K 0 - 1‖ ≤ Real.exp 0 - 1
    rw [Hexagon.Packet.Spectral.initial,sub_self,Real.exp_zero,sub_self]
    exact (_root_.norm_zero (E := Operators (Mass K))).le
  | cons a l ih =>
    change ‖Hexagon.Packet.Spectral.U K (a.dt + time l) - recombine A a * product A l‖ ≤
      Real.exp (cost A a + total A l) - 1
    rw [← Hexagon.Packet.Spectral.group,Real.exp_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (recombine A a * Hexagon.Packet.Spectral.U K (time l)) _).trans ?_
    rw [← sub_mul,← mul_sub]
    have h₁ : ‖(Hexagon.Packet.Spectral.U K a.dt - recombine A a) * Hexagon.Packet.Spectral.U K (time l)‖ ≤ cost A a :=
      (norm_mul_le (Hexagon.Packet.Spectral.U K a.dt - recombine A a) (Hexagon.Packet.Spectral.U K (time l))).trans
        (mul_le_of_le_one_right (norm_nonneg (Hexagon.Packet.Spectral.U K a.dt - recombine A a)) (U_bound K _))
    have h₂ := (norm_mul_le (recombine A a) (Hexagon.Packet.Spectral.U K (time l) - product A l)).trans
      (mul_le_mul (recombine_bound A a) ih (norm_nonneg (Hexagon.Packet.Spectral.U K (time l) - product A l)) (Real.exp_pos _).le)
    exact (add_le_add h₁ h₂).trans (by linarith only [Real.add_one_le_exp (cost A a)])

theorem stability (A : LocalStep K) (l : List Step) :
    ‖Hexagon.Packet.Spectral.U K (time l) - product A l‖ ≤ Real.exp (total A l) * total A l := by
  refine (cumulative A l).trans ?_
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-total A l)) (Real.exp_pos (total A l)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  linarith only [he]

lemma total_exact (K : Body) (l : List Step) : total (exactStep K) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cost (exactStep K) a + total (exactStep K) l = 0
    rw [ih,cost,recombine_exact,sub_self,add_zero]
    exact _root_.norm_zero (E := Operators (Mass K))

lemma factors_exact (K : Body) (l : List Step) (p : Hexagon.Packet.Spectral.Paths l) :
    factors (exactStep K) l p = follow K l p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Fin a.count × Hexagon.Packet.Spectral.Paths l at p
    obtain ⟨i,p⟩ := p
    rw [factors,follow,ih,exactStep,mul_assoc]

end LocalStep

end Polygon.Transfer.NormalForm
