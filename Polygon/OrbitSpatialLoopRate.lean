import Polygon.OrbitSpatialLoop

/-! # One rapidly decreasing edge in a cycle of polynomially growing kernels -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Tail MeasureTheory Set Filter Topology
variable {g : Plane → ℝ} {s u v : Set Plane} {a b : ℝ}
    {α : Type} {n : ℕ} {S : α → Set Plane} {F G : α → SpatialKernel}

theorem loop_rapid_bound (hg : Integrable g) (hp : ∀ y, 0 ≤ g y)
    (w : Fin (n+1) → α) (i : Fin (n+1)) {h : ℝ} (hh : 0 < h) (j : ℕ)
    (M B : ℝ)
    (hb : Link g (predecessor (S (w (Fin.last n))) S w i)
      (S (w i)) (atStep F G w i) (B * h^(j+2*n)))
    (hc : ∀ l, l ≠ i → Link g (predecessor (S (w (Fin.last n))) S w l)
      (S (w l)) (atStep F G w l) (M/h^2)) :
    ‖loop F G n w‖ ≤ (B * M^n * (∫ y, g y)^(n+1)) * h^j := by
  let C := fun l => if l = i then B * h^(j+2*n) else M/h^2
  have he (l) : Link g (predecessor (S (w (Fin.last n))) S w l)
      (S (w l)) (atStep F G w l) (C l) := by
    by_cases hl : l = i
    · subst l
      simpa only [C,if_true] using hb
    simpa only [C,if_neg hl] using hc l hl
  refine (loop_bound hg hp w C he).trans_eq ?_
  rw [← Finset.mul_prod_erase _ C (Finset.mem_univ i)]
  have hC : ∏ l ∈ Finset.univ.erase i, C l = (M / h^2)^n := by
    calc
      _ = ∏ _l ∈ Finset.univ.erase i, M/h^2 := by
        apply Finset.prod_congr rfl
        intro l hl
        exact if_neg (Finset.mem_erase.mp hl).1
      _ = _ := by simp [div_pow]
  rw [hC,show C i = _ from if_pos rfl,pow_add,pow_mul,div_pow]
  field_simp

end Polygon.Hexagon.Packet.Spectral.Window
