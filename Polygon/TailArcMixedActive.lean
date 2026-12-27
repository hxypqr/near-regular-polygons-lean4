import Polygon.TailArcMixedBase

/-! Strictly positive signed edge lengths imply that every prescribed
support line is active. At a maximizing corner the direction must be
between its two incident normals. -/

noncomputable section
namespace Polygon.CornerRate.Cyclic
open Set Real Tangential

variable {n : ℕ} {θ δ : Fin n → ℝ} (F : Cyclic θ δ) {h : Fin n → ℝ}

include F in
private lemma face_injective {i j : Fin n} (he : face (θ i) = face (θ j)) : i = j := by
  by_contra h
  have hx := LinearMap.congr_fun he (ray 1 (θ j))
  rw [Tangential.eval, Tangential.eval, sub_self, cos_zero, one_mul, one_mul] at hx
  exact F.separated h hx

private lemma peak (hp : ∀ i, 0 < F.edgeLength h i) (i j : Fin n)
    (hm : ∀ k, face (θ j) (F.sideVertex h k) ≤ face (θ j) (F.sideVertex h i)) :
    face (θ j) (F.sideVertex h i) = h j := by
  by_cases hij : i = j
  · subst j
    exact F.vertex_face h i
  obtain ⟨β, hβ, hj⟩ := F.between i j hij
  have he : face (θ i + β) = face (θ j) := by
    rcases hj with ha|ha
    · rw [ha]
    rw [ha, face_periodic]
  rcases hβ.1.eq_or_lt with hδ|hδ
  · rw [← hδ, F.forward] at he
    rw [← F.face_injective he, F.vertex_next]
  rcases le_or_gt β π with hb|hb
  · have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hδ)
      ((sub_lt_self β (F.gap i).1).trans_le hb)
    have hstep := F.edge_advance h i β
    rw [he] at hstep
    exact False.elim (by linarith only [hstep, hm (F.next i), mul_pos (hp (F.next i)) hs])
  have hs := sin_pos_of_pos_of_lt_pi
    (sub_pos.mpr (hβ.2.trans_lt (sub_lt_self _ (F.gap _).1))) (by linarith only [hb])
  rw [sin_two_pi_sub] at hs
  have hstep := F.edge_step h i β
  rw [he] at hstep
  exact False.elim (by linarith only [hstep, hm (F.next.symm i), mul_pos (hp i) hs])

lemma vertex_le (hp : ∀ i, 0 < F.edgeLength h i) (i j : Fin n) :
    face (θ j) (F.sideVertex h i) ≤ h j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => face (θ j) (F.sideVertex h k)) ⟨i, Finset.mem_univ _⟩
  exact (hk i (Finset.mem_univ _)).trans_eq
    (F.peak hp k j fun a => hk a (Finset.mem_univ _))

lemma vertex_strict (hp : ∀ i, 0 < F.edgeLength h i) (i : Fin n) :
    face (θ i) (F.sideVertex h (F.next i)) < h i := by
  have hs := F.edge_advance h i 0
  rw [add_zero, zero_sub, sin_neg, F.vertex_face, mul_neg, ← sub_eq_add_neg] at hs
  exact hs.trans_lt (sub_lt_self _ (mul_pos (hp _) (F.gap_sin_pos i)))

lemma interior_point (hp : ∀ i, 0 < F.edgeLength h i) :
    ∃ q : Plane, ∀ i, face (θ i) q < h i := by
  haveI : Nonempty (Fin n) := F.nonempty
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr F.nonempty
  refine ⟨(n : ℝ)⁻¹ • ∑ i, F.sideVertex h i, ?_⟩
  intro i
  rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ (by positivity), map_sum]
  have hl : (∑ j, face (θ i) (F.sideVertex h j)) < ∑ _j : Fin n, h i :=
    Finset.sum_lt_sum (fun j _ => F.vertex_le hp j i)
      ⟨F.next i, Finset.mem_univ _, F.vertex_strict hp i⟩
  simpa using hl

lemma support_corners (hp : ∀ i, 0 < F.edgeLength h i) (i : Fin n) :
    support (range (F.sideVertex h)) (θ i) = h i := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, mem_range_self i, F.vertex_face h i⟩, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact F.vertex_le hp j i

end Polygon.CornerRate.Cyclic
