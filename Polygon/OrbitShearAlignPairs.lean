import Polygon.OrbitShearAlignVaried
import Polygon.MirrorSites

/-! # Turning a mirror string into its center and its independent pairs -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing Finset Real
variable {n N : ℕ} [NeZero n]

lemma sum_pairs (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range (2*N+1), f j = f N + ∑ j ∈ range N, (f j + f (2*N-j)) := by
  rw [show 2*N+1 = N+1+N by omega,sum_range_add,sum_range_succ,sum_add_distrib]
  have h : ∑ j ∈ range N, f (N+1+j) = ∑ j ∈ range N, f (2*N-j) := by
    apply sum_bij (fun j _ => N-1-j)
    · intro j hj
      simp only [mem_range] at *
      omega
    · intro a ha b hb h
      simp only [mem_range] at *
      omega
    · intro b hb
      simp only [mem_range] at *
      exact ⟨N-1-b,by omega,by omega⟩
    · intro j hj
      simp only [mem_range] at hj
      congr 1
      omega
  rw [h]
  ring

/-- Angle in radians, with the full diffraction period added in the
unscaled angular variable. -/
def depthAngle (n : ℕ) (u : ℝ) (c : Fin 2) (a : ℕ → ℤ) (j : ℕ) :=
  2*π/n * (u+c.val+j+(a j:ℝ)*(2*M n))

lemma depthAngle_lift (u : ℝ) (c : Fin 2) (a : ℕ → ℤ) (j : ℕ) :
    Lift n (units n (depthAngle n u c a j)) (u+c.val+j) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨a j,?_⟩
  rw [depthAngle,units,mul_div_cancel_left₀ _ (by positivity)]

lemma depthAngle_eq (u : ℝ) (c : Fin 2) (a : ℕ → ℤ) (j : ℕ) :
    depthAngle n u c a j =
      Mirror.shift n (Mirror.angle n u c.val j) (a j) + (a j:ℝ)*(2*π) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold depthAngle Mirror.shift Mirror.angle M
  push_cast
  field_simp
  ring

lemma edgeG_period (hn : 3 ≤ n) (i : ZMod n) (t : ℝ) (k : ℤ) (x : space n) :
    edgeG hn i (t + k * (2*π)) x = edgeG hn i t x := by
  simp only [edgeG,Mirror.side,Mirror.radius,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi,
    ← add_assoc (π/(n:ℝ)) _ ((k:ℝ)*(2*π)),sin_add_int_mul_two_pi]

lemma edge_pair (hn : 3 ≤ n) (u : ℝ) (c : Fin 2) (a : ℕ → ℤ) (j : ℕ) (x : space n) :
    edgeG hn (c.val+j) (depthAngle n u c a j) x +
      edgeG hn (c.val-j) (depthAngle n u c a j) x =
      (mirrorEdges hn).atDepth u c.val j (a j) x := by
  rw [depthAngle_eq,edgeG_period,edgeG_period,Mirror.Edges.atDepth,Mirror.pairForm_apply]
  simp only [Mirror.row,edgeG,Int.cast_natCast]

theorem stringG_pairs (hn : 3 ≤ n) (hN : n ∣ N) (u : ℝ) (c : Fin 2) (a : ℕ → ℤ)
    (x : space n) :
    stringG hn (2*N) (c.val:ZMod n) (depthAngle n u c a) x =
      (1:ℝ)/2 * (mirrorEdges hn).atDepth u c.val N (a N) x +
      ∑ j ∈ range N, (mirrorEdges hn).atDepth u c.val j (a j) x := by
  have h0 : (N:ZMod n) = 0 := (ZMod.natCast_eq_zero_iff N n).mpr hN
  rw [stringG,sum_pairs]
  congr 1
  · have h := edge_pair hn u c a N x
    rw [h0,add_zero,sub_zero] at h
    rw [show min N (2*N-N) = N by omega,h0,add_zero,← h]
    ring
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show min j (2*N-j) = j by omega,show min (2*N-j) (2*N-(2*N-j)) = j by omega,
    Nat.cast_sub (by omega : j ≤ 2*N),Nat.cast_mul,h0,mul_zero,zero_sub,← sub_eq_add_neg]
  exact edge_pair hn u c a j x

end Polygon.Transfer.Shear.Order

