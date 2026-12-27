import Polygon.OrbitRouteFree
import Polygon.OrbitRouteNormalization

/-! # Unfolding a finite list of physical impacts with arbitrary endpoints

Only completed flights are required to hit a side, and the final
straight interval can be truncated anywhere. This also allows a
straight interval tangent to a seam. Return of position and velocity
implies the doubled-word test, without a condition on orientation. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {x : space n} {K : Body}
    {p v y u q : Plane} {t s : ℝ} {w : List (Fin n)}

inductive Sweep (x : space n) (K : Body) :
    Plane → Plane → ℝ → List (Fin n) → Plane → Plane → Prop
  | straight {p v : Plane} {t : ℝ} (ht : 0 ≤ t) :
      Sweep x K p v t [] (line p v t) v
  | step {p v y u : Plane} {t s : ℝ} {i : Fin n} {l : List (Fin n)}
      (hf : Flight K p v s) (he : line p v s ∈ edge x i)
      (tail : Sweep x K (line p v s) (reflect x i v) (t-s) l y u) :
      Sweep x K p v t (i :: l) y u

theorem Trip.sweep (h : Trip x K q p v t w) : ∃ u, Sweep x K p v t w q u := by
  induction h with
  | stop hf he _ => rw [← he];exact ⟨_,.straight hf.pos.le⟩
  | step hf he _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u,.step hf he hu⟩

namespace Sweep

lemma nonnegative (h : Sweep x K p v t w y u) : 0 ≤ t := by
  induction h with
  | straight ht => exact ht
  | step hf _ _ ih => linarith [hf.pos]

lemma run (h : Sweep x K p v t w y u) : TimedRun x K p v w (t*‖v‖) := by
  induction h with
  | straight ht => exact mul_nonneg ht (norm_nonneg _)
  | @step p v y u t s i l hf he _ ih =>
    refine ⟨s,hf,he,?_⟩
    rw [mirror_speed,sub_mul] at ih
    exact ih

lemma unfold_line (h : Sweep x K p v t w y u) (r : ℝ) :
    Path.iso x w (line y u r) = line p v (t+r) := by
  rw [Path.iso_move]
  induction h with
  | straight ht => rw [move];change line _ _ _ = _;unfold line;module
  | @step p v y u t s i l hf he _ ih =>
    rw [move,Function.comp_apply,ih,show t-s+r = t+r-s by ring,← reflect_shift _ he]
    exact bounce_twice _ _ _

lemma unfold_point (h : Sweep x K p v t w y u) :
    Path.iso x w y = line p v t := by
  simpa only [line,zero_smul,add_zero] using h.unfold_line 0

lemma cut (h : Sweep x K p v t w y u) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ (z l : List (Fin n)) (q d : Plane), w = z ++ l ∧ Sweep x K p v s z q d := by
  induction h generalizing s with
  | straight ht => exact ⟨[],[],_,_,rfl,.straight hs⟩
  | @step p v y u t r i l hf he _ ih =>
    rcases le_total s r with hsr|hrs
    · exact ⟨[],i::l,_,_,rfl,.straight hs⟩
    obtain ⟨z,l',q,d,hl,hq⟩ := ih (sub_nonneg.mpr hrs) (sub_le_sub_right hst r)
    exact ⟨i::z,l',q,d,by rw [List.cons_append,hl],.step hf he hq⟩

lemma proper_time (h : Sweep x K p v t w y u) (hs : 0 < s) :
    Sweep x K p (s • v) (t/s) w y (s • u) := by
  have he (p v : Plane) (t : ℝ) : line p (s • v) (t/s) = line p v t := by
    rw [line,line,smul_smul,div_mul_cancel₀ _ hs.ne']
  induction h with
  | @straight p v t ht => rw [← he p v t];exact .straight (div_nonneg ht hs.le)
  | @step p v y u t r i l hf hh _ ih =>
    have hf' : Flight K p (s • v) (r/s) := by
      refine ⟨div_pos hf.pos hs,?_,by rw [he];exact hf.ends⟩
      intro a ha
      rw [line,smul_smul]
      exact hf.inside _ ⟨mul_pos ha.1 hs,(lt_div_iff₀ hs).mp ha.2⟩
    have hsm : reflect x i (s • v) = s • reflect x i v := by
      rw [reflect,reflect,real_inner_smul_right,smul_sub,smul_smul]
      congr 2
      ring
    apply Sweep.step hf' (i:=i)
    · rw [he];exact hh
    · rw [he,hsm,← sub_div];exact ih

lemma periodic (h : Sweep x K p v t w p v) (ht : 0 < t) (hv : v ≠ 0) :
    Period x K p w := by
  have he := h.unfold_point
  refine ⟨?_,?_,?_⟩
  · rw [he,line,add_ne_left]
    exact smul_ne_zero ht.ne' hv
  · rw [he,h.unfold_line]
    unfold line
    module
  · have hu := (h.proper_time ht).run
    rw [div_self ht.ne',one_mul] at hu
    change TimedRun x K p (Path.iso x w p-p) w (dist (Path.iso x w p) p)
    rw [he,dist_eq_norm,line,add_sub_cancel_left]
    exact hu

end Sweep
end Polygon.Transfer.Shear.Billiard
