import Polygon.BridgeChord

/-! Interpolation over two directed edges. Even when the nearest
points are interior, the aligned endpoint gaps compensate both losses. -/
noncomputable section
namespace Polygon.Chord
open Set Real
open scoped RealInnerProductSpace

def along (x y : Plane) (t : ℝ) := (1-t) • x + t • y

lemma quadratic (x y z : Plane) (t : ℝ) :
    dist (along x y t) z ^ 2 =
      (1-t) * dist x z ^ 2 + t * dist y z ^ 2 - t*(1-t) * dist x y ^ 2 := by
  rw [along,dist_eq_norm,show (1-t) • x + t • y - z =
    (1-t) • (x-z) + t • (y-z) by module,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    dist_eq_norm,dist_eq_norm,dist_eq_norm,show x-y = x-z-(y-z) by abel,
    norm_sub_sq_real (x-z) (y-z)]
  simp only [Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma interp {x y z w : Plane} (hx : dist x y = 1) (hz : dist z w = 1)
    (h₁ : 2 ≤ dist x z ^ 2) (h₂ : 2 ≤ dist y w ^ 2)
    (h₃ : 1 ≤ dist y z ^ 2) (h₄ : 1 ≤ dist x w ^ 2)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    1 + (1-u-v)^2 ≤ dist (along x y u) (along z w v)^2 := by
  rw [quadratic,dist_comm x,dist_comm y,quadratic,quadratic,hx,hz,
    dist_comm z x,dist_comm w x,dist_comm z y,dist_comm w y]
  have hu' := sub_nonneg.mpr hu.2
  have hv' := sub_nonneg.mpr hv.2
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu' hv'),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hu.1 hv.1),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hu.1 hv'),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hu' hv.1)]

variable {n : ℕ} [NeZero n]

def onEdge (i : Fin n) (u : ℝ) := along (vertex n i) (vertex n (i+1)) u

lemma shift (i j : Fin n) (t : ℝ) :
    OrbitMark.shift i (onEdge j t) = onEdge (i+j) t := by
  simp only [onEdge,along,map_add,map_smul,OrbitMark.shift_vertex,add_assoc]

theorem distance (hn : 3 ≤ n) {k : Fin n} (hk : 2 ≤ k.val) (hk' : k.val + 2 ≤ n)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    1 + (1-u-v)^2 ≤ dist (onEdge (0:Fin n) u) (onEdge k v)^2 := by
  have h₁ : (1:Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h₂ : (k+1).val = k.val+1 := by
    rw [Fin.val_add,h₁,Nat.mod_eq_of_lt (by omega)]
  apply interp (side hn 0) (side hn k) _ _ _ _ hu hv
  · exact double hn (by simp [hk]) (by simp [hk'])
  · rw [zero_add]
    exact double hn (by omega) (by omega)
  · rw [zero_add]
    exact single hn (by omega)
  · exact single hn (by rw [Fin.val_zero,h₂];omega)

theorem separated (hn : 3 ≤ n) (i : Fin n) {k : Fin n} (hk : 2 ≤ k.val)
    (hk' : k.val + 2 ≤ n) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    1 ≤ dist (onEdge i u) (onEdge (i+k) v)^2 := by
  have h := (OrbitMark.shift i).isometry.dist_eq (onEdge (0:Fin n) u) (onEdge k v)
  rw [shift,shift,add_zero] at h
  rw [h]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (distance hn hk hk' hu hv)

end Polygon.Chord
