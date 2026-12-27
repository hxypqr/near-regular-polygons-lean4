import Polygon.OrbitGramEnergy

/-! # A single corner kills the kernel of the cyclic graph form -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


theorem Spaced.definite (h : G.Spaced u) (hc : G.cuts.Nonempty) (hb : ∀ i, b i ^ 2 = 1)
    (hp : ∀ i, 0 < p i) (z x : Samples k) (hx : x ≠ 0) :
    0 < G.graphForm b ((u,p),z) x x := by
  have hw (i) : 0 ≤ G.edgeForm b ((u,p),z) x x i ∧
      (G.edgeForm b ((u,p),z) x x i = 0 →
        (i ∈ G.cuts → x i = 0) ∧ (x (previous i) = 0 → x i = 0)) := by
    simp only [edgeForm]
    split
    · rename_i hi
      have ha := wt_pos (hp i) ((h i).1 hi).1 (z (previous i))
      have hd := wt_pos (hp i) ((h i).1 hi).2 (z i)
      simp only [mul_assoc,← sq]
      refine ⟨by positivity,fun hh => ?_⟩
      have hy : x i = 0 := by
        by_contra he
        exact (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
          (mul_pos hd (sq_pos_of_ne_zero he))).ne' hh
      exact ⟨fun _ => hy,fun _ => hy⟩
    · rename_i hi
      have hd := wt_pos (hp i) ((h i).2 hi) (jump b z i)
      rw [mul_assoc,← sq]
      refine ⟨by positivity,fun hh => ⟨fun he => (hi he).elim,fun he => ?_⟩⟩
      have hy := sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hd.ne')
      rw [jump,he,sub_zero] at hy
      exact (mul_eq_zero.mp hy).resolve_left (by intro he; simpa [he] using hb i)
  unfold graphForm
  have ha (i) (_ : i ∈ Finset.univ) := (hw i).1
  refine lt_of_le_of_ne (Finset.sum_nonneg ha) fun he => ?_
  have ht (i) := (hw i).2 ((Finset.sum_eq_zero_iff_of_nonneg ha).mp he.symm i (Finset.mem_univ _))
  obtain ⟨i,hi⟩ := hc
  exact hx (propagate_frame x i ((ht i).1 hi) fun j => (ht j).2)

theorem Spaced.positive (h : G.Spaced u) (hc : G.cuts.Nonempty) (hb : ∀ i, b i ^ 2 = 1)
    (hp : ∀ i, 0 < p i) (z : Samples k) :
    Gram.Positive (G.graphForm b) ((u,p),z) := by
  refine ⟨?_,?_,?_,h.definite hc hb hp z,fun _ _ => h.smooth b p z⟩
  · intro v x y
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold edgeForm
    split <;> ring
  · intro v x y w
    unfold graphForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [edgeForm,jump,Pi.add_apply]
    split <;> ring
  · intro v r x y
    unfold graphForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [edgeForm,jump,Pi.smul_apply,smul_eq_mul]
    split <;> ring

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

