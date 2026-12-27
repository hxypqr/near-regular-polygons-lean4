import Polygon.Lines

/-! Incidence and transversality for the unit-side reference polygon. -/
noncomputable section
namespace Polygon.Contact
open Real Tangential
open scoped RealInnerProductSpace
variable {n : ℕ} [NeZero n]

lemma advance (hn : 3 ≤ n) (i : Fin n) :
    (i+1).val = i.val+1 ∨ (i+1).val = 0 ∧ i.val+1 = n := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  rcases lt_or_ge (i.val+1) n with h|h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have he : i.val+1 = n := by omega
    exact Or.inr ⟨by rw [he,Nat.mod_self],he⟩

lemma turn (hn : 3 ≤ n) (i : Fin n) :
    (↑(i+1).val:ℝ) * (2*π/n) = i.val * (2*π/n) + 2*(π/n) ∨
    (↑(i+1).val:ℝ) * (2*π/n) = i.val * (2*π/n) + 2*(π/n) - 2*π := by
  rcases advance hn i with h | ⟨h,k⟩
  · left
    rw [h,Nat.cast_add,Nat.cast_one]
    ring
  · right
    rw [h,Nat.cast_zero,zero_mul]
    have hk : (i.val:ℝ)+1 = n := by exact_mod_cast k
    linear_combination -2*(π/n)*hk - 2*(geom hn).2.1

lemma transverse (hn : 3 ≤ n) (i : Fin n) :
    det (normal n (i-1)) (normal n i) ≠ 0 := by
  suffices h : ∀ j : Fin n, 0 < det (normal n j) (normal n (j+1)) by
    simpa only [sub_add_cancel] using (h (i-1)).ne'
  obtain ⟨hd,he,_,_⟩ := geom hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2*(π/n) by positivity) (by nlinarith)
  intro j
  have hdet (s t : ℝ) : det (ray 1 s) (ray 1 t) = sin (t-s) := by
    simp [det,ray,sin_sub]
    ring
  rw [normal,normal,hdet,add_sub_add_right_eq_sub]
  rcases turn hn j with h|h
  · rw [h,add_sub_cancel_left]
    exact hs
  · rw [h,sub_right_comm,add_sub_cancel_left,sin_sub_two_pi]
    exact hs

lemma edge_end (hn : 3 ≤ n) (i : Fin n) :
    dot (normal n i) (vertex n (i+1)) = apothem n := by
  rw [normal,dot_eval,ray_inner,vertex_expr,eval]
  rcases turn hn i with h|h
  · rw [h,add_sub_add_left_eq_sub, show π/n - 2*(π/n) = -(π/n) by ring, cos_neg]
    rfl
  · rw [h,sub_sub_eq_add_sub,show (i.val:ℝ)*(2*π/n) + π/n + 2*π -
        (i.val*(2*π/n) + 2*(π/n)) = -(π/n) + 2*π by ring,cos_add_two_pi,cos_neg]
    rfl

lemma edge_strict (hn : 3 ≤ n) (i j : Fin n) (h₀ : j ≠ i) (h₁ : j ≠ i+1) :
    dot (normal n i) (vertex n j) < apothem n := by
  obtain ⟨hd,he,hr,_⟩ := geom hn
  have h3 : 3*(π/n) ≤ π := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h0 : j.val ≠ i.val := fun e => h₀ (Fin.ext e)
  have h1 : j.val ≠ (i+1).val := fun e => h₁ (Fin.ext e)
  have hij := (i+1).isLt
  have hh := advance hn i
  have h2 : i.val + 2 ≤ j.val ∨ j.val + 1 ≤ i.val := by omega
  have h3' : i.val+2 ≤ j.val+n := by omega
  have h4 : j.val+1 ≤ i.val+n := by omega
  rw [dot_eval,normal,ray_inner,vertex_expr,eval,apothem]
  apply mul_lt_mul_of_pos_left _ hr
  apply lt_of_le_of_lt _
    (cos_lt_cos_of_nonneg_of_le_pi hd.le h3 (by linarith : π/n < 3*(π/n)))
  rw [show 2*π/n = 2*(π/n) by ring]
  apply cos_bound (by positivity)
  · rcases h2 with h|h
    · have : (i.val:ℝ)+2 ≤ j.val := by exact_mod_cast h
      exact le_trans (by nlinarith) (neg_le_abs _)
    · have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
      exact le_trans (by nlinarith) (le_abs_self _)
  · have h₃ : (i.val:ℝ)+2 ≤ j.val+n := by exact_mod_cast h3'
    have h₄ : (j.val:ℝ)+1 ≤ i.val+n := by exact_mod_cast h4
    rw [abs_le]
    constructor <;> nlinarith

theorem reference_frame (hn : 3 ≤ n) :
    Frame (normal n) (fun _ => apothem n) (vertex n) := by
  refine ⟨?_,edge_end hn,edge_strict hn, fun i _ _ => joint_unique (transverse hn i)⟩
  intro i
  rw [normal,dot_eval,ray_inner,vertex_expr,eval,add_sub_cancel_left]
  rfl

end Polygon.Contact
