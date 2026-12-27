import Polygon.OrbitDensityMark

/-! # Invariance of the geometric observations under changes of cyclic marking -/
noncomputable section
namespace Polygon.Transfer.Shear.Mark
open Real OrbitMark
open scoped Fin.CommRing
variable {n r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
variable (hn : 5 ≤ n) (S : Selection n A (Fin r)) (O : Fin k → Order n r (Fin r))
  (hr : 3 ≤ r) (hk : 0 < k) (hg : ∀ i, (O i).legal S.F)

local notation "B" => Order.family O S hn hr hk hg

theorem same_length {i i' : Fin k} (h : Cyclic hn S O i i') :
    (B).length i = (B).length i' := by
  obtain ⟨j,hj⟩ := (cyclic_iff hn S O i i').mp h
  have he : ∀ t, ((B).circuits i').legs t = ((B).circuits i).legs (t+j) := hj
  symm
  funext x
  unfold CircuitFamily.length totalLength
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.addRight j) (fun t => (((B).circuits i).legs t).length x)

theorem same_weight {i i' : Fin k} (h : Cyclic hn S O i i') :
    (B).W i = (B).W i' := by
  obtain ⟨j,hj⟩ := (cyclic_iff hn S O i i').mp h
  have he : ∀ t, ((B).circuits i').legs t = ((B).circuits i).legs (t+j) := hj
  have hh : ((B).circuits i').hits = ((B).circuits i).hits := by
    unfold Circuit.hits
    simp_rw [he]
    exact Equiv.sum_comp (Equiv.addRight j) (fun t => (((B).circuits i).legs t).word.length)
  symm
  unfold CircuitFamily.W
  rw [Circuit.W,Circuit.W,hh]
  congr 1
  simp only [alpha,betaRay,he,show ∀ t : Fin r, t-1+j = t+j-1 by intro t; abel]
  exact Equiv.prod_comp (Equiv.addRight j)
    (fun t => diffraction n (alpha ((B).circuits i).legs t) (betaRay ((B).circuits i).legs t) /
      √((((B).circuits i).legs t).length 0))

theorem invariant {i i' : Fin k} (h : Cyclic hn S O i i') :
    (B).W i = (B).W i' ∧ (B).first i = (B).first i' := by
  refine ⟨same_weight hn S O hr hk hg h,?_⟩
  unfold CircuitFamily.first
  rw [same_length hn S O hr hk hg h]

end Polygon.Transfer.Shear.Mark
