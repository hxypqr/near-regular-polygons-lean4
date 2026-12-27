import Polygon.OrbitShearAlignPairs
import Polygon.OrbitEdgePhysical

/-! # The prescribed grid of depths gives exactly the physical side terms -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing Finset
variable {n d : ℕ} [NeZero n] (choice : Fin d → Mirror.Site n → ℤ)

/-- Group depths into `d` successive copies of the `n`-edge grid.
The final center has no shift. -/
def gridShift (c : Fin 2) (j : ℕ) : ℤ :=
  if h : j < d*n then
    let v : Fin d × Fin n := finProdFinEquiv.symm ⟨j,h⟩
    choice v.1 (c,v.2)
  else 0

omit [NeZero n] in
lemma gridShift_pair (c : Fin 2) (i : Fin d) (j : Fin n) :
    gridShift choice c (finProdFinEquiv (i,j)).val = choice i (c,j) := by
  rw [gridShift,dif_pos (finProdFinEquiv (i,j)).isLt]
  change choice (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (c,(finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = _
  rw [Equiv.symm_apply_apply]

def gridAngle (u : ℝ) (c : Fin 2) := depthAngle n u c (gridShift choice c)

lemma grid_sum (hn : 3 ≤ n) (u : ℝ) (c : Fin 2) (x : space n) :
    ∑ j ∈ range (d*n),
      (mirrorEdges hn).atDepth u c.val j (gridShift choice c j) x =
    ∑ i : Fin d, ∑ j : Fin n, (mirrorEdges hn).setting u (c,j) (choice i (c,j)) x := by
  let f := fun j : ℕ => (mirrorEdges hn).atDepth u c.val j (gridShift choice c j) x
  change ∑ j ∈ range (d*n), f j = _
  rw [← Fin.sum_univ_eq_sum_range f,← Equiv.sum_comp finProdFinEquiv
    (fun j : Fin (d*n) => f j.val),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold f
  rw [gridShift_pair]
  change (mirrorEdges hn).atDepth u c.val (↑(j.val+n*i.val)) (choice i (c,j)) x = _
  push_cast
  rw [Mirror.Edges.depth_period]
  rfl

theorem grid_string (hn : 3 ≤ n) (u : ℝ) (c : Fin 2) (x : space n) :
    stringG hn (2*(d*n)) (c.val:ZMod n) (gridAngle choice u c) x =
      (1:ℝ)/2 * (mirrorEdges hn).setting u (c,0) 0 x +
      ∑ i : Fin d, ∑ j : Fin n, (mirrorEdges hn).setting u (c,j) (choice i (c,j)) x := by
  rw [gridAngle,stringG_pairs hn (dvd_mul_left n d),grid_sum choice]
  rw [show gridShift choice c (d*n) = 0 by simp [gridShift]]
  have he : ((d*n : ℕ) : ℤ) = (0:ℤ) + (n:ℤ)*d := by push_cast; ring
  rw [he,Mirror.Edges.depth_period]
  rfl

theorem grid_target (D : Physical n) (hn : 3 ≤ n) (b u : ℝ) (x : space n) :
    D.variation b u x +
      (stringG hn (2*(d*n)) 0 (gridAngle choice u 0) x +
       stringG hn (2*(d*n)) 1 (gridAngle choice u 1) x) = D.target hn b u choice x := by
  have h₀ := grid_string choice hn u 0 x
  have h₁ := grid_string choice hn u 1 x
  rw [show (0 : Fin 2).val = 0 by decide,Nat.cast_zero] at h₀
  rw [show (1 : Fin 2).val = 1 by decide,Nat.cast_one] at h₁
  rw [h₀,h₁,Physical.target]
  simp only [Mirror.Site,Fintype.sum_prod_type,Fin.sum_univ_two,sum_add_distrib]
  ring

end Polygon.Transfer.Shear.Order

