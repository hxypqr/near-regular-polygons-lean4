import Polygon.CornerRateLine
import Polygon.CornerRateTrapezoid

/-! Translation of origin in the area formula. The cyclic width
operator is symmetric and kills every linear support function. -/

noncomputable section
namespace Polygon.CornerRate
open Real MeasureTheory Set Tangential

variable {n : ℕ} {h g : ℝ → ℝ}

private lemma reindex [NeZero n] (h g : Fin n → ℝ) :
    (∑ i, h i * g (i+1)) = ∑ i, g i * h (i-1) := by
  have he := Equiv.sum_comp (Equiv.addRight (1:Fin n)) (fun i => g i * h (i-1))
  simpa [mul_comm] using he

private lemma pair_sum [NeZero n] (hn : 3 ≤ n) (h : ℝ → ℝ)
    (hg : Function.Periodic g (2*π)) :
    (∑ i : Fin n, h (normal i)*width g i)*sin (turn n) =
    (∑ i : Fin n, h (normal i)*g (normal (i+1))) +
    (∑ i : Fin n, h (normal i)*g (normal (i-1))) -
    (∑ i : Fin n, h (normal i)*g (normal i)*(2*cos (turn n))) := by
  rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_assoc,width_relation hn hg]
  ring

theorem width_symmetric (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hg : Function.Periodic g (2*π)) :
    (∑ i : Fin n, h (normal i)*width g i) = ∑ i : Fin n, g (normal i)*width h i := by
  haveI : NeZero n := ⟨by omega⟩
  apply mul_right_cancel₀ (turn_sin hn).ne'
  rw [pair_sum hn h hg,pair_sum hn g hh]
  have h₁ := reindex (fun i : Fin n => h (normal i)) (fun i => g (normal i))
  have h₂ := reindex (fun i : Fin n => g (normal i)) (fun i => h (normal i))
  rw [h₁,h₂,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (h (normal i))]

lemma areaForm_shifted (hn : 3 ≤ n) (hh : Function.Periodic h (2*π)) (q : Plane) :
    areaForm n (shifted h q) = areaForm n h := by
  unfold areaForm
  have he := width_symmetric hn (shifted_periodic hh q) hh
  simp_rw [shifted_width hn] at he ⊢
  rw [he]

lemma volume_shifted (n : ℕ) (h : ℝ → ℝ) (q : Plane) :
    volume.real (shape n (shifted h q)) = volume.real (shape n h) := by
  have he : shape n (shifted h q) = (fun x => x+q) ⁻¹' shape n h := by
    ext x
    change (∀ i : Fin n, face (normal i) x ≤ h (normal i) - face (normal i) q) ↔
      ∀ i : Fin n, face (normal i) (x+q) ≤ h (normal i)
    simp only [map_add,le_sub_iff_add_le]
  rw [he,Measure.real_def,measure_preimage_add_right]
  rfl

lemma coords_exists (θ d t : ℝ) : ∃ x, face θ x = d ∧ tangent θ x = t := by
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (f:=(frame θ).toLinearMap)
    (frame θ).injective (!₂[d,t] : Plane)
  change (!₂[face θ x,tangent θ x] : Plane) = !₂[d,t] at hx
  exact ⟨x,congrArg (fun z : Plane => z 0) hx,congrArg (fun z : Plane => z 1) hx⟩

private lemma strict_one [NeZero n] (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 < width h i) (j : Fin n) :
    ∃ x ∈ shape n h, face (normal j) x < h (normal j) := by
  let i := j-1
  obtain ⟨x,hx,ht⟩ := coords_exists (normal i) (h (normal i)) (-leftEnd h i)
  have hwidth := hw i
  rw [width_eq] at hwidth
  have hl : tangent (normal i) x < rightEnd h i := by linarith
  have hm : x ∈ shape n h :=
    (side_iff hn hh (fun k => (hw k).le) i x hx).mpr ⟨ht.ge,hl.le⟩
  refine ⟨x,hm,?_⟩
  have he : face (normal i+turn n) x < h (normal i+turn n) := by
    rw [turn_right,hx]
    rw [rightEnd,edgeOffset,lt_div_iff₀ (turn_sin hn)] at hl
    linarith
  have hface : Function.Periodic (fun θ => face θ x) (2*π) := by
    intro θ
    simp [face,cos_add_two_pi,sin_add_two_pi]
  have hi : i+1 = j := sub_add_cancel _ _
  rcases next_normal hn i with h'|h'
  · rwa [h',hi] at he
  rw [h',hi,hh] at he
  exact (hface _).symm.trans_lt he

theorem strict_point (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 < width h i) :
    ∃ q : Plane, ∀ i : Fin n, 0 < shifted h q (normal i) := by
  haveI : NeZero n := ⟨by omega⟩
  choose x hx hs using strict_one hn hh hw
  refine ⟨(n:ℝ)⁻¹ • ∑ i, x i,?_⟩
  intro i
  rw [shifted,sub_pos,map_smul,smul_eq_mul,inv_mul_lt_iff₀ (by positivity),map_sum]
  have hle : (∑ j, face (normal i) (x j)) < ∑ _j : Fin n, h (normal i) :=
    Finset.sum_lt_sum (fun j _ => hx j i) ⟨i,Finset.mem_univ _,hs i⟩
  simpa using hle

end Polygon.CornerRate
