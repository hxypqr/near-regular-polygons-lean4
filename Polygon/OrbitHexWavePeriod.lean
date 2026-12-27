import Polygon.OrbitHexWavePrimitive
import Polygon.OrbitHexGradedWave

/-! A periodic vertex-free path cannot have one of the selected lengths.
Squaring the developed isometry allows orientation-reversing words. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real OrbitMark Physical Transfer Graded
open scoped ComplexConjugate

lemma reflected_delta (i : Label) (p q : Plane) :
    plus (fire i p - fire i q) = plus (side i)^2 * conj (plus (p-q)) := by
  have ha : fire i p - fire i q =
      (2 * inner ℝ (side i) (p-q)) • side i - (p-q) := by
    rw [fire_eq,fire_eq,inner_sub_right,inner_sub_right,inner_sub_right]
    module
  rw [ha]
  have hu : (side i 0)^2+(side i 1)^2 = 1 := by
    have hh : ‖side i‖^2 = 1 := by rw [side_unit (by decide)];norm_num
    simpa [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] using hh
  generalize side i = v at *
  generalize p-q = z
  apply Complex.ext
  · simp [plus,sq,PiLp.inner_apply,Fin.sum_univ_two]
    linear_combination z 0*hu
  · simp [plus,sq,PiLp.inner_apply,Fin.sum_univ_two]
    linear_combination z 1*hu

lemma word_delta (w : Word) : ∃ c : ℂ,
    (∀ p q, plus (run w p - run w q) = c * plus (p-q)) ∨
    (∀ p q, plus (run w p - run w q) = c * conj (plus (p-q))) := by
  induction w with
  | nil => exact ⟨1,Or.inl (by simp [run])⟩
  | cons i w ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨plus (side i)^2 * conj c,?_⟩
    rcases h with h|h
    · right
      intro p q
      rw [run,reflected_delta,h,map_mul,mul_assoc]
    · left
      intro p q
      rw [run,reflected_delta,h,map_mul,starRingEnd_self_apply,mul_assoc]

theorem double_translate (w : Word) (p v : Plane)
    (hv : v ≠ 0) (h0 : run w p = p+v) (h1 : run w (p+v) = p+v+v) :
    run w (run w 0) = (2:ℝ) • v := by
  have hn : plus v ≠ 0 := (map_ne_zero_iff _ plus_inj).mpr hv
  have hs : run w (run w p) - run w (run w 0) = p - 0 := by
    apply plus_inj
    obtain ⟨c,h|h⟩ := word_delta w
    · have ht := h (p+v) p
      rw [h1,h0,add_sub_cancel_left,add_sub_cancel_left] at ht
      have hc : c = 1 := mul_right_cancel₀ hn (ht.symm.trans (one_mul _).symm)
      rw [h,h,hc,one_mul,one_mul]
    · have ht := h (p+v) p
      rw [h1,h0,add_sub_cancel_left,add_sub_cancel_left] at ht
      have hk := congrArg (starRingEnd ℂ) ht
      simp only [map_mul,starRingEnd_self_apply] at hk
      have hc : c * conj c = 1 := by
        apply mul_right_cancel₀ hn
        rw [one_mul,mul_assoc,← hk,← ht]
      rw [h,h,map_mul,starRingEnd_self_apply,← mul_assoc,hc,one_mul]
  rw [h0,h1,sub_zero] at hs
  have he : run w (run w 0) = p + v + v - p := by
    rw [eq_sub_iff_add_eq]; exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hs).symm
  rw [he]
  module

lemma Lattice.run_mem {p : Plane} (hp : Lattice p) (w : Word) : Lattice (run w p) := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact ih.reflect _

theorem vertex_free (j : Fin 12) (w : Word) (p v : Plane)
    (h0 : run w p = p+v) (h1 : run w (p+v) = p+v+v) :
    ‖v‖ ≠ baseLength (trials j) := by
  intro h
  have hv : 0 < ‖v‖ := h.symm ▸ (family (trials_pos j)).pos
  have hzero : Lattice 0 := ⟨0,0,by push_cast;ext i;fin_cases i <;> simp [lat]⟩
  have hm := ((hzero.run_mem w).run_mem w).sq
  rw [double_translate w p v (norm_pos_iff.mp hv) h0 h1,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2),h,mul_pow] at hm
  have hx := Radical.base.div_mem hm (Radical.base.pow_mem (show (2:ℝ) ∈ Radical.base by simp) 2)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)^2 ≠ 0)] at hx
  exact no_period j hx

end Polygon.Hexagon.Packet
