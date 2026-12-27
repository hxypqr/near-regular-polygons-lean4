import Polygon.OrbitShearRecutTiling
import Polygon.OrbitCylinderReframe

/-! # A seam in a transverse frame is one inclined side in one strip -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark Billiard RegularTiles
variable {n : ℕ} {u v : ℝ} {j : ℤ} {s : Bool}

lemma integral_seam (hn : 5 ≤ n) (hv : v ∈ Set.Ioo (0:ℝ) π)
    (h : atWall n j s v = 0 ∨ atWall n j s v = wedge n) :
    ∃ k : ℕ, k+2 ≤ n ∧ v = ((k:ℝ)+1)*(π/n) := by
  have hw : (((n:ℤ)-2:ℤ):ℝ)*(π/n) = wedge n := by push_cast;unfold wedge;field_simp
  obtain ⟨m,hm⟩ : ∃ m : ℤ, v = m*(π/n) := by
    rcases h with h|h <;> cases s <;> simp [atWall,oriented] at h
    · exact ⟨j,by linarith⟩
    · exact ⟨-j,by push_cast;linarith⟩
    · exact ⟨j-((n:ℤ)-2),by rw [Int.cast_sub,sub_mul,hw];linarith⟩
    · exact ⟨((n:ℤ)-2)-j,by rw [Int.cast_sub,sub_mul,hw];linarith⟩
  have hp : 0 < π/n := by positivity
  have h₀ : 0 < (m:ℝ) := pos_of_mul_pos_left (hm ▸ hv.1) hp.le
  have h₁ : (m:ℝ) < n := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [← hm,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact hv.2
  have : 0 < m := by exact_mod_cast h₀
  have : m < n := by exact_mod_cast h₁
  refine ⟨m.toNat-1,by omega,?_⟩
  rw [hm,show ((m.toNat-1:ℕ):ℝ)+1 = (m:ℝ) by exact_mod_cast
    (show ((m.toNat-1:ℕ):ℤ)+1=m by omega)]

lemma seam_cell (hn : 5 ≤ n) {k : ℕ} (hk : k+2 ≤ n) {d : ℝ} (hd : switch d) :
    ∃ P : Itinerary n, P.first.j = k ∧ P.first.left = false ∧ P.first.u = d*half n k false ∧
      P.casts (width n k) (d*cos (((k:ℝ)+1)*(π/n))) := by
  have hu : |d*half n k false| = half n k false := by
    rw [abs_mul,hd.abs,one_mul,abs_of_nonneg (half_ge_zero hn hk _)]
  have hv : |d*half n k true| = half n k true := by
    rw [abs_mul,hd.abs,one_mul,abs_of_nonneg (half_ge_zero hn hk _)]
  let C : Cell n := ⟨k,hk,false,false,d*half n k false,d*half n k true,hu.le,hv.le⟩
  have he : C.ends := hv
  let P : Itinerary n := ⟨C,[],by simp,hu,by simpa using he⟩
  refine ⟨P,rfl,rfl,rfl,by simp [P,C],?_⟩
  intro D hD
  have hh : D = C := by simpa [P] using hD
  subst D
  refine ⟨0,?_⟩
  simp only [C,Cell.dest,Cell.origin,Bool.false_eq_true,if_false,add_zero,Int.cast_zero,
    zero_mul,← side_height hn]
  change d*(height n (k+2)/2-height n k/2)*width n k =
    width n k * (d*(height n (k+2)/2)-d*(height n k/2))
  ring

variable [NeZero n]

lemma base_has (i : Fin n) {k : ℕ} (hk : k+2 ≤ n) : Has n k false (base i k) := by
  refine ⟨hk,i,1,?_⟩
  simp [Room.image,tile,ortho_one]

lemma seam_speed (i : Fin n) (k : ℕ) (t r : ℝ) :
    (base i k).speed (r*sin t) (r*cos t) =
      r • turn (((k:ℝ)-1)*(π/n)+t) (side i) := by
  rw [add_comm (((k:ℝ)-1)*(π/n)),← turn_comp]
  change (r*sin t) • J (up i k) + (r*cos t) • up i k = r • turn t (up i k)
  rw [turn,rot_apply,smul_add,smul_smul,smul_smul,add_comm]

open scoped Fin.CommRing in
lemma seam_upper (hn : 5 ≤ n) (i : Fin n) (k : ℕ) (t r : ℝ) :
    (base i k).speed (r*sin t) (r*cos t) =
      r • turn (t-((k:ℝ)+1)*(π/n)) (side (i+(k:Fin n))) := by
  rw [seam_speed,Core.side_n hn,turn_comp]
  unfold Twist.angle
  rw [show ((k:ℝ)-1)*(π/n)+t = t-((k:ℝ)+1)*(π/n)+2*k*(π/n) by ring]

end Polygon.Transfer.Shear.Axis.Strips.Sector

