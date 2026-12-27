import Polygon.OrbitShearRecutTile

/-! # Physical directions of the cut rooms -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.RegularTiles
open Real OrbitMark
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {p q : Plane}

def Lattice (n : ℕ) [NeZero n] (p : Plane) :=
  ∀ i : Fin n, ∃ k : ℤ, p = turn (k*(π/n)) (side i)

lemma Lattice.rotate (h : Lattice n p) (j : ℤ) : Lattice n (turn (j*(π/n)) p) := by
  intro i
  obtain ⟨k,hk⟩ := h i
  exact ⟨j+k,by rw [hk,turn_comp,Int.cast_add,add_mul]⟩

lemma Lattice.neg (h : Lattice n p) : Lattice n (-p) := by
  have hh := h.rotate n
  rw [Int.cast_natCast,mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne n) : (n:ℝ) ≠ 0)] at hh
  simpa [turn,rot_apply] using hh

lemma lattice_side (hn : 5 ≤ n) (i : Fin n) : Lattice n (side i) := by
  intro k
  refine ⟨2*((i-k).val : ℤ),?_⟩
  have he := Core.side_n hn k (i-k).val
  rw [Fin.cast_val_eq_self,show k+(i-k) = i by abel] at he
  push_cast
  exact he

lemma Rim.lattice (hn : 5 ≤ n) (h : Rim n p q) : Lattice n (q-p) := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact lattice_side hn i
  simpa only [side,neg_sub] using (lattice_side hn i).neg

lemma lattice_up (hn : 5 ≤ n) (i : Fin n) (j : ℕ) (g : DihedralGroup n) :
    Lattice n (ortho g (up i j)) := by
  have hd : Lattice n (ortho g (side i)) := by
    rw [side,map_sub]
    exact (Rim.push g i).lattice hn
  rcases ortho_J g with h|h
  · simpa [up,turn,rot_apply,h] using hd.rotate ((j:ℤ)-1)
  · simpa only [up,turn,rot_apply,h,neg_mul,Int.cast_neg,Int.cast_sub,Int.cast_natCast,
      Int.cast_one,cos_neg,sin_neg,map_add,map_smul,neg_smul,smul_neg] using hd.rotate (-((j:ℤ)-1))

lemma Has.lattice (hn : 5 ≤ n) (h : Has n j a F) : Lattice n F.Y := by
  obtain ⟨_,i,g,rfl⟩ := h
  cases a
  · exact lattice_up hn i j g
  · change Lattice n (ortho g (-(up i j)))
    rw [map_neg]
    exact (lattice_up hn i j g).neg

lemma Has.ortho (hn : 5 ≤ n) (h : Has n j a F) :
    ‖F.X‖ = 1 ∧ ‖F.Y‖ = 1 ∧ inner ℝ F.X F.Y = 0 := by
  obtain ⟨_,i,g,rfl⟩ := h
  cases a <;> simp [Room.image,tile,Room.opposite,base,J_norm,up_norm hn,
    LinearIsometryEquiv.inner_map_map,J_inner_self]

lemma Has.aligned (hn : 5 ≤ n) (h : Has n j a F) (i : Fin n) (x y : ℝ) :
    Aligned i (F.speed x y) x y := by
  obtain ⟨hx,hy,ho⟩ := h.ortho hn
  obtain ⟨k,hk⟩ := h.lattice hn i
  constructor
  · simp [Room.speed,norm_add_sq_real,norm_smul,hx,hy,real_inner_smul_left,
      real_inner_smul_right,ho,sq_abs]
  · refine ⟨k,?_⟩
    rw [← hk,real_inner_comm]
    simp [Room.speed,inner_add_left,real_inner_smul_left,ho,
      hy]

end Polygon.Transfer.Shear.Axis.Strips.RegularTiles

