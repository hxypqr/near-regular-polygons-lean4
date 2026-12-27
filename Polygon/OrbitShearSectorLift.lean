import Polygon.OrbitCylinderReframe

/-! # Aligning a complete angular interval on the metric double -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real
variable {n : ℕ} {j : ℤ} {s : Bool} {u v b : ℝ}

lemma align (hn : 5 ≤ n) (h : SameProng (wedge n) (atWall n j s v) b) :
    ∃ (i : ℤ) (a : Bool), atWall n i a v = b ∧
      ∀ w : ℝ, SameProng (wedge n) (atWall n j s w) (atWall n i a w) := by
  have hw := wedge_pos hn
  have he : (((n:ℤ)-2:ℤ):ℝ)*(π/n) = wedge n := by
    push_cast
    unfold wedge
    field_simp
  obtain ⟨k,hk⟩ := Real.cos_eq_cos_iff.mp (Eq.symm h)
  let m := 2*k*((n:ℤ)-2)
  have hm : (m:ℝ)*(π/n) = 2*k*wedge n := by
    unfold m
    rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat,mul_assoc,he]
  rcases hk with hk|hk
  · have hf (w : ℝ) : atWall n (j-m) s w = atWall n j s w - 2*k*wedge n := by
      rw [atWall,atWall,Int.cast_sub,sub_mul,hm]
      ring
    refine ⟨j-m,s,?_,?_⟩
    · rw [hf]
      field_simp at hk
      linarith
    · intro w
      rw [SameProng,hf,show π*(atWall n j s w-2*k*wedge n)/wedge n =
        π*atWall n j s w/wedge n - k*(2*π) by field_simp,cos_sub_int_mul_two_pi]
  · have hf (w : ℝ) : atWall n (m-j) (!s) w = 2*k*wedge n - atWall n j s w := by
      rw [atWall,atWall,Int.cast_sub,sub_mul,hm]
      cases s <;> simp [oriented] <;> ring
    refine ⟨m-j,!s,?_,?_⟩
    · rw [hf]
      field_simp at hk
      linarith
    · intro w
      rw [SameProng,hf,show π*(2*k*wedge n-atWall n j s w)/wedge n =
        -(π*atWall n j s w/wedge n) + k*(2*π) by field_simp;ring,cos_add_int_mul_two_pi,cos_neg]

lemma shift (hn : 5 ≤ n) (j k : ℤ) (s : Bool) :
    ∃ i : ℤ, ∀ t : ℝ, atWall n j s (k*π+t) = atWall n i s t := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  cases s
  · refine ⟨j-k*n,fun t => ?_⟩
    simp only [atWall,oriented,Bool.false_eq_true,if_false,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,sub_mul,mul_assoc,mul_div_cancel₀ _ hn']
    ring
  · refine ⟨j+k*n,fun t => ?_⟩
    simp only [atWall,oriented,if_true,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,
      mul_assoc,mul_div_cancel₀ _ hn']
    ring

lemma span (hv : v ∈ Set.Ioo (0:ℝ) π) (hu : u ∈ Set.Ioo (0:ℝ) π) :
    |atWall n j s u-atWall n j s v| < π := by
  obtain ⟨ha,hb⟩ := hv
  obtain ⟨hc,hd⟩ := hu
  cases s <;> simp [atWall,oriented,abs_lt] <;> constructor <;> linarith

end Polygon.Transfer.Shear.Axis.Strips.Sector

