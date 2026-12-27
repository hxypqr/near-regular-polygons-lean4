import Polygon.OrbitShearRecutTileFrame
import Polygon.OrbitShearRecutFaces

/-! # Strict interior of the straight paths in a reference room -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.RegularTiles.Has
open Real OrbitMark Billiard
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {u v s r : ℝ} {K : Body}

lemma span (h : Has n j a F) : F.X = J F.Y ∨ F.X = -J F.Y := by
  obtain ⟨_,i,g,rfl⟩ := h
  rcases ortho_J g with he|he
  · left
    cases a <;> simp [tile,Room.image,Room.opposite,base,he]
  · right
    cases a <;> simp [tile,Room.image,Room.opposite,base,he]

lemma positive (h : Has n j a F) : 0 < width n j := by
  have hj := h.1
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ hn,mul_comm _ π]
  apply mul_lt_mul_of_pos_left _ pi_pos
  exact_mod_cast (show j+1 < n by omega)

lemma across_active (hn : 5 ≤ n) (h : Has n j a F) {i : Fin n}
    (he : face 0 i (F.locate 0 u) = 1)
    (hf : face 0 i (F.locate (width n j) v) = 1) : face 0 i F.Y ≠ 0 := by
  intro hy
  rw [Room.face_eval,hy] at he hf
  have hx := (mul_eq_zero.mp (show width n j * face 0 i F.X = 0 by linarith)).resolve_left h.positive.ne'
  have hu : face 0 i (J F.Y) = 0 := by
    rcases h.span with ha|ha
    · rwa [← ha]
    · rw [ha,map_neg] at hx
      linarith
  have ho := congrArg (face 0 i) (resolve_frame F.Y F.o)
  rw [(h.ortho hn).2.1,one_pow,one_smul,map_add,map_smul,map_smul,hy,hu,smul_zero,
    smul_zero,add_zero] at ho
  linarith

variable (hn : 5 ≤ n) (H : Arena (0 : space n) K)
include hn H

lemma left_mem (h : Has n j a F) (hu : |u| ≤ half n j a) : F.locate 0 u ∈ K.pts := by
  apply Room.chord_mem H _ hu
  intro t ht
  obtain ⟨i,he⟩ := h.first hn ht
  rw [he]
  exact H.vertex_mem _

lemma right_mem (h : Has n j a F) (hu : |u| ≤ half n j (!a)) :
    F.locate (width n j) u ∈ K.pts := by
  apply Room.chord_mem H _ hu
  intro t ht
  obtain ⟨i,he⟩ := h.last hn ht
  rw [he]
  exact H.vertex_mem _

lemma across (h : Has n j a F) (hu : |u| ≤ half n j a) (hv : |v| ≤ half n j (!a))
    (ht : |u| < half n j a ∨ |v| < half n j (!a)) :
    clear (0 : space n) (F.locate 0 u) (F.locate (width n j) v) := by
  intro i
  by_contra! hc
  have he := le_antisymm ((H.inside _).mp (h.left_mem hn H hu) i) hc.1
  have hf := le_antisymm ((H.inside _).mp (h.right_mem hn H hv) i) hc.2
  apply h.across_active hn he hf
  rcases ht with ht|ht
  · exact Room.chord_saturated H (fun _ h₀ => h.left_mem hn H h₀.le) ht he
  · exact Room.chord_saturated H (fun _ h₀ => h.right_mem hn H h₀.le) ht hf

lemma wall_test (h : Has n j a F) (hs : switch s) (hr : 0 < r) (hr' : r < 1)
    {i : Fin n} (hi : 1 ≤ face 0 i (F.wall n j a s r)) :
    (∀ u, |u| ≤ half n j a → s*u < half n j a → face 0 i (F.locate 0 u) < 1) ∧
    (∀ v, |v| ≤ half n j (!a) → s*v < half n j (!a) →
      face 0 i (F.locate (width n j) v) < 1) := by
  have hl := h.left_mem hn H (u := s*half n j a)
    (by rw [abs_mul,hs.abs,one_mul,abs_of_nonneg (half_ge_zero hn h.1 _)])
  have hv := h.right_mem hn H (u := s*half n j (!a))
    (by rw [abs_mul,hs.abs,one_mul,abs_of_nonneg (half_ge_zero hn h.1 _)])
  rw [Room.wall_endpoints,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hi
  have ha := (H.inside _).mp hl i
  have hb := (H.inside _).mp hv i
  have he := ha.eq_of_not_lt (by intro hx;nlinarith)
  have hf := hb.eq_of_not_lt (by intro hx;nlinarith)
  have hn' := h.across_active hn he hf
  rw [Room.face_eval] at he hf
  constructor
  · intro u hu h₀
    refine ((H.inside _).mp (h.left_mem hn H hu) i).lt_of_ne fun e => ?_
    rw [Room.face_eval] at e
    have hd := mul_right_cancel₀ hn' (show u * face 0 i F.Y = s*half n j a * face 0 i F.Y by linarith)
    rcases hs with rfl|rfl <;> linarith
  · intro v hu h₀
    refine ((H.inside _).mp (h.right_mem hn H hu) i).lt_of_ne fun e => ?_
    rw [Room.face_eval] at e
    have hd := mul_right_cancel₀ hn'
      (show v * face 0 i F.Y = s*half n j (!a) * face 0 i F.Y by linarith)
    rcases hs with rfl|rfl <;> linarith

end Polygon.Transfer.Shear.Axis.Strips.RegularTiles.Has

