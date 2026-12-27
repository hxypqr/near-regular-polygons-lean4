import Polygon.OrbitShearRecutCharts

/-! # The next incoming section at an interior port -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
open Real
variable {n : ℕ}

lemma zero_height (n : ℕ) : height n 0 = 0 := by simp [height,Unfolding.chord]
lemma end_height (hn : 5 ≤ n) : height n n = 0 := by
  rw [height,Unfolding.chord,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),sin_pi,zero_div]

lemma next_cell (hn : 5 ≤ n) (C : Cell n) (he : ¬C.ends) :
    ∃ D : Cell n, C.follows D := by
  have hl : |C.v| < height n C.stop/2 := C.upper.lt_of_ne he
  have h₀ : 0 < height n C.stop := by linarith [abs_nonneg C.v]
  have h₁ : C.stop ≠ 0 := by intro h;rw [h,zero_height] at h₀;linarith
  have h₂ : C.stop ≠ n := by intro h;rw [h,end_height hn] at h₀;linarith
  have hv := C.valid
  have hj : ∃ (j : ℕ) (a : Bool), j+2 ≤ n ∧ C.stop = (if a then j+2 else j) ∧
      (C.j=j → C.stop=1 ∨ C.stop+1=n) := by
    cases h : C.right with
    | false =>
      have he : C.stop = C.j+2 := by simp [Cell.stop,h]
      by_cases ht : C.stop+1=n
      · exact ⟨C.j,true,hv,he,fun _ => .inr ht⟩
      · exact ⟨C.j+2,false,by omega,he,by omega⟩
    | true =>
      have he : C.stop = C.j := by simp [Cell.stop,h]
      by_cases ht : C.stop=1
      · exact ⟨C.j,false,hv,he,fun _ => .inl ht⟩
      · exact ⟨C.j-2,true,by omega,by simp;omega,by omega⟩
  obtain ⟨j,a,hj,hk,hm⟩ := hj
  have hs : |C.v| ≤ height n (if a then j+2 else j)/2 := hk ▸ hl.le
  let D : Cell n := ⟨j,hj,a,true,C.v,0,hs,by
    rw [abs_zero,if_pos rfl]
    exact div_nonneg (height_nonneg hn (by omega)) (by norm_num)⟩
  exact ⟨D,hk,rfl,hl,hm⟩

lemma width_min (hn : 5 ≤ n) : ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, j+2 ≤ n → δ ≤ width n j := by
  let s := Finset.range (n-1)
  obtain ⟨j,hj,he⟩ := Finset.exists_min_image s (width n)
    (show s.Nonempty from ⟨0,Finset.mem_range.mpr (by omega)⟩)
  have hm := Finset.mem_range.mp hj
  have hp : 0 < width n j := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ)<n),mul_comm _ π]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : j+1 < n)) pi_pos
  exact ⟨_,hp,fun i hi => he i (Finset.mem_range.mpr (by omega))⟩

end Polygon.Transfer.Shear.Axis.Strips.Scan

