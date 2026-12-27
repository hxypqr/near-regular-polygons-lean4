import Polygon.CornerRateCovariance

/-! Ordered finite systems of supporting lines. The permutation lists
successive directions. With the angular origin moved to any one of
them, every other direction lies between its two neighbours. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real Tangential

structure Cyclic {m : ℕ} (θ δ : Fin m → ℝ) where
  nonempty : Nonempty (Fin m)
  next : Equiv.Perm (Fin m)
  gap : ∀ i, δ i ∈ Ioo 0 π
  adjacent : ∀ i, θ i + δ i = θ (next i) ∨ θ i + δ i = θ (next i) + 2*π
  between : ∀ i j, i ≠ j → ∃ α ∈ Icc (δ i) (2*π - δ (next.symm i)),
    θ i + α = θ j ∨ θ i + α = θ j + 2*π

namespace Cyclic

variable {m : ℕ} {θ δ : Fin m → ℝ} (F : Cyclic θ δ)
variable {H : Set Plane}

lemma face_periodic (a : ℝ) : face (a+2*π) = face a := by
  ext x
  simp [face,cos_add_two_pi,sin_add_two_pi]

lemma face_sub_periodic (a : ℝ) : face (a-2*π) = face a := by
  rw [← face_periodic (a-2*π),sub_add_cancel]

lemma forward (i : Fin m) : face (θ i + δ i) = face (θ (F.next i)) := by
  rcases F.adjacent i with h|h
  · rw [h]
  rw [h,face_periodic]

lemma backward (i : Fin m) : face (θ i - δ (F.next.symm i)) = face (θ (F.next.symm i)) := by
  have h := F.adjacent (F.next.symm i)
  rw [Equiv.apply_symm_apply] at h
  rcases h with h|h
  · rw [show θ i - δ (F.next.symm i) = θ (F.next.symm i) by linarith]
  rw [show θ i - δ (F.next.symm i) = θ (F.next.symm i)-2*π by linarith,face_sub_periodic]

lemma ahead (H : Set Plane) (i : Fin m) :
    support H (θ i+δ i) = support H (θ (F.next i)) := by
  rw [support,support,F.forward]

lemma behind (H : Set Plane) (i : Fin m) :
    support H (θ i-δ (F.next.symm i)) = support H (θ (F.next.symm i)) := by
  rw [support,support,F.backward]

include F in
lemma separated {i j : Fin m} (hij : i ≠ j) : cos (θ i - θ j) ≠ 1 := by
  obtain ⟨α,hα,he⟩ := F.between i j hij
  have h₁ := (F.gap i).1.trans_le hα.1
  have h₂ := hα.2.trans_lt (sub_lt_self _ (F.gap _).1)
  intro h
  have hh : cos α = 1 := by
    rcases he with he|he
    · rw [show α = -(θ i-θ j) by linarith,cos_neg,h]
    rw [show α = -(θ i-θ j)+2*π by linarith,cos_add_two_pi,cos_neg,h]
  obtain ⟨z,hz⟩ := (cos_eq_one_iff _).mp hh
  rcases le_or_gt z 0 with h|h
  · have hz' : (z:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [pi_pos]
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  nlinarith [pi_pos]

include F in
lemma positive {x : Plane} (hx : x ≠ 0) : ∃ i, 0 < face (θ i) x := by
  by_contra! h
  haveI := F.nonempty
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => face (θ i) x)
    Finset.univ_nonempty
  have hu := hi (F.next i) (Finset.mem_univ _)
  have hl := hi (F.next.symm i) (Finset.mem_univ _)
  rw [← F.forward i,turn_right] at hu
  rw [← F.backward i,turn_left] at hl
  have ht (j : Fin m) : face (θ i) x ≤ face (θ i) x * cos (δ j) :=
    by simpa using mul_le_mul_of_nonpos_left (cos_le_one (δ j)) (h i)
  have hs (j : Fin m) := sin_pos_of_pos_of_lt_pi (F.gap j).1 (F.gap j).2
  have he : tangent (θ i) x = 0 := by
    rcases lt_trichotomy (tangent (θ i) x) 0 with ht'|ht'|ht'
    · linarith only [hl,ht (F.next.symm i),mul_pos (neg_pos.mpr ht') (hs (F.next.symm i))]
    · exact ht'
    · linarith only [hu,ht i,mul_pos ht' (hs i)]
  have hh : face (θ i) x = 0 := by
    by_contra hn
    have hne : cos (δ i) < 1 := by
      have hd := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (F.gap i).2.le (F.gap i).1
      rwa [cos_zero] at hd
    rw [he,zero_mul,zero_add] at hu
    exact (mul_neg_of_neg_of_pos (lt_of_le_of_ne (h i) hn) (sub_pos.mpr hne)).not_ge
      (by linarith only [hu])
  have hn := frame_norm (θ i) x
  rw [he,hh] at hn
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]

end Cyclic
end Polygon.CornerRate
