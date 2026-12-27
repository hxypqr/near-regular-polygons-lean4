import Polygon.OrbitMarkRotation
import Polygon.Contact
import Polygon.Reference

/-! Chord lower bounds for the unit-side reference and the negative part
of the slope appearing in the bridge comparison. -/
noncomputable section
namespace Polygon.Chord
open Tangential Real Set
open scoped RealInnerProductSpace
variable {n : ℕ} 

lemma pair (hn : 3 ≤ n) (i j : Fin n) :
    dist (vertex n i) (vertex n j)^2 =
      2*((2 * sin (π/n))⁻¹)^2*(1 - cos (((i.val:ℝ)-j.val)*(2*(π/n)))) := by
  have hr := (geom hn).2.2.1
  have sc (r t : ℝ) : ray r t = r • ray 1 t := by
    ext k
    fin_cases k <;> simp [ray]
  rw [vertex_expr,vertex_expr,dist_eq_norm,norm_sub_sq_real,ray_norm hr.le,ray_norm hr.le,
    sc _ (i.val * (2*π/n)),real_inner_smul_left,Contact.ray_inner,eval]
  rw [show (i.val:ℝ)*(2*π/n)-j.val*(2*π/n) = (i.val-j.val : ℝ)*(2*(π/n)) by ring]
  ring

lemma standard (hn : 3 ≤ n) :
    2*((2 * sin (π/n))⁻¹)^2*(1 - cos (2*(π/n))) = 1 := by
  have h : 0 < 2 * sin (π/n) := inv_pos.mp (geom hn).2.2.1
  have hp : sin (π/n) ≠ 0 := by linarith
  rw [cos_two_mul]
  field_simp
  linarith [sin_sq_add_cos_sq (π/n)]

lemma side [NeZero n] (hn : 3 ≤ n) (i : Fin n) : dist (vertex n i) (vertex n (i+1)) = 1 := by
  have hd : dist (vertex n i) (vertex n (i+1)) = dist (vertex n 0) (vertex n 1) := by
    simpa only [OrbitMark.shift_vertex,add_zero] using
      (OrbitMark.shift i).isometry.dist_eq (vertex n 0) (vertex n 1)
  rw [hd]
  have he := pair hn (0:Fin n) 1
  rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),Nat.cast_zero,Nat.cast_one,
    zero_sub,neg_mul,one_mul,cos_neg,standard hn] at he
  nlinarith [dist_nonneg (x := vertex n 0) (y := vertex n 1)]

lemma bound (hn : 3 ≤ n) {i j : Fin n} {m : ℕ} (hm : 0 < m)
    (hl : i.val + m ≤ j.val) (hu : j.val + m ≤ i.val + n) :
    2*((2 * sin (π/n))⁻¹)^2*(1 - cos (m*(2*(π/n)))) ≤
      dist (vertex n i) (vertex n j)^2 := by
  obtain ⟨hd,he,_⟩ := geom hn
  rw [pair hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  apply cos_bound (by positivity)
  · apply le_trans _ (neg_le_abs _)
    have : (i.val:ℝ) + m ≤ j.val := by exact_mod_cast hl
    nlinarith
  · have h : (j.val:ℝ) + m ≤ i.val + (n:ℝ) := by exact_mod_cast hu
    have h' : (i.val:ℝ) + m ≤ j.val := by exact_mod_cast hl
    have h'' : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    rw [abs_le]
    constructor <;> nlinarith

lemma single (hn : 3 ≤ n) {i j : Fin n} (hl : i.val < j.val) :
    1 ≤ dist (vertex n i) (vertex n j)^2 := by
  have h := bound hn (m := 1) (i := i) (j := j) (by decide) hl (by omega)
  rwa [Nat.cast_one,one_mul,standard hn] at h

lemma double (hn : 3 ≤ n) {i j : Fin n} (hl : i.val + 2 ≤ j.val)
    (hu : j.val + 2 ≤ i.val + n) :
    2 ≤ dist (vertex n i) (vertex n j)^2 := by
  apply le_trans _ (bound hn (m := 2) (i := i) (j := j) (by decide) hl hu)
  obtain ⟨hd,he,_⟩ := geom hn
  have hp : 0 ≤ cos (2*(π/n)) := by
    apply cos_nonneg_of_mem_Icc
    have h₄ : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    constructor <;> nlinarith [pi_pos]
  rw [Nat.cast_ofNat,cos_two_mul]
  have he' := standard (n := n) hn
  linarith only [he',congrArg (fun x => x * cos (2*(π/n))) he',hp]

end Polygon.Chord
