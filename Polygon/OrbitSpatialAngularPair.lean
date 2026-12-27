import Polygon.OrbitSpatialAngularRotate

/-! # Control a cyclic trace difference by the norm of one neighboring pair -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

def cost (n : ℕ) (R M : ℝ) := (M+(R^n)^2*M)/2

lemma cost_nonneg (n : ℕ) (R : ℝ) (hm : 0 ≤ M) : 0 ≤ cost n R M := by
  unfold cost
  positivity

theorem head_pair (b : HilbertBasis ι ℂ Ambient)
    (X Y : Fin (m+4) → Op) (hr : 0 ≤ R) (hm : 0 ≤ M)
    (hu : ∀ i, ‖X i‖ ≤ R ∧ Square (X i) M)
    (he : ∀ i, i ≠ 0 → i ≠ 1 → X i = Y i) :
    ‖spatialTrace b (List.ofFn X).prod - spatialTrace b (List.ofFn Y).prod‖ ≤
      ‖X 0 * X 1 - Y 0 * Y 1‖ * cost m R M := by
  let idx := fun i : Fin (m+2) => i.succ.succ
  let w := fun i : Fin m => X (idx i.succ.succ)
  have ht : (fun i : Fin (m+2) => Y i.succ.succ) = fun i => X (idx i) := by
    funext i
    exact (he _ (by simp) (by intro h; have := congrArg Fin.val h; simp at this)).symm
  have hw : ‖(List.ofFn w).prod‖ ≤ R^m := by
    simpa only [List.length_ofFn] using prod_bound (u:=List.ofFn w) hr
      (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact (hu _).1)
  have h₀ := (hu (idx 0)).2
  have h₁ := (hu (idx (Fin.succ 0))).2.right (List.ofFn w).prod
  have hh := h₀.front_norm h₁ b (X 0 * X 1) (Y 0 * Y 1)
  have hk : ‖(List.ofFn w).prod‖^2*M ≤ (R^m)^2*M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) hm
  have expand (f : Fin (m+4) → Op) : (List.ofFn f).prod = f 0 * f 1 *
      (List.ofFn fun i : Fin (m+2) => f i.succ.succ).prod := by
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.prod_cons,mul_assoc]
    rfl
  rw [expand X,expand Y,ht]
  simp only [List.ofFn_succ,List.prod_cons,← mul_assoc] at hh ⊢
  exact hh.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right hk _) (by norm_num)) (norm_nonneg _))

end Polygon.Transfer.NormalForm.Sectors.Angular

