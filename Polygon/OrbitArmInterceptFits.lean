import Polygon.OrbitArmInterceptSlope

/-! # Exact terminal isometries and the marked endpoint frames

The heading of the virtual edge and the parity determine the full
orthogonal linear part. One marked vertex then fixes the translation. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
variable {n a b : ℕ} [NeZero n] {p s : List (Fin n)} {T : ℝ}

lemma frame_unique (hn : 5 ≤ n) {i : Fin n} (ho : parity p = parity s)
    (hf : frame p (OrbitMark.side i) = frame s (OrbitMark.side i)) (z : Plane) :
    frame p z = frame s z := by
  have hr : frame p (J (OrbitMark.side i)) = frame s (J (OrbitMark.side i)) := by
    have ht (x : Plane) : J x = turn (π/2) x := by simp [turn,rot_apply]
    rw [ht,frame_turn,frame_turn,ho,hf]
  have he := resolve_frame (OrbitMark.side i) z
  rw [side_unit (by omega),one_pow,one_smul] at he
  rw [← he,map_add,map_add,map_smul,map_smul,map_smul,map_smul,hf,hr]

lemma frame_nil (z : Plane) : frame ([] : List (Fin n)) z = z := rfl

lemma side_ray (hn : 5 ≤ n) (a : ℕ) (hb : 0 < b) :
    ray (axis false (0:Fin n)) 1 (gentle n (4*n*a) ((2*n*b:ℕ):ℝ))
      (((2*n*b:ℕ):ℝ) * w n 2) =
      frame [(0:Fin n)] (vector false (0:Fin n) a b) := by
  rw [← side_X,ray,vector,← side_slope hn a hb,axis_side,frame_cons]
  rw [frame_nil,map_sub,map_smul,map_smul,flip_J,flip_side,map_neg]
  module

lemma chord_ray (hn : 5 ≤ n) (a : ℕ) (hb : 0 < b) :
    ray (axis true (0:Fin n)) (-1) (steep n (4*n*a) ((2*n*b:ℕ):ℝ))
      (chordX n ((2*n*b:ℕ):ℝ)) = vector true (0:Fin n) a b := by
  rw [← chord_X hn,ray,vector,← chord_slope hn a hb]
  module

variable {V : Type} [AddCommGroup V] [Module ℝ V] {W : Word V}

lemma end_frames (hn : 5 ≤ n) {c : Bool} (hw : Wind c (0:Fin n) W)
    (hfold : ∀ z, develop s z = fold c (0:Fin n) z)
    (hframe : ∀ z, frame p z = frame s z)
    (he : develop p (vertex n (stop c 0)) =
      vertex n 0 + frame s (vector c (0:Fin n) a b)) (z : Plane) :
    develop p z = fold c (0:Fin n) (z+(W.wind (a,b)).v) := by
  have hv := hw.eval hn a b
  have hwind := W.eval_wind (a,b)
  simp only [Int.cast_natCast] at hwind
  rw [hwind] at hv
  have hh := frame_diff hn p z (vertex n (stop c 0))
  have hk := frame_diff hn s (z+(W.wind (a,b)).v) (vertex n 0)
  rw [hfold,hfold,fold_vertex hn] at hk
  rw [he,hframe,← hv] at hh
  rw [sub_eq_iff_eq_add.mp hh,sub_eq_iff_eq_add.mp hk]
  simp only [map_add,map_sub]
  abel

lemma Track.side_frames (hn : 5 ≤ n) (hb : 0 < b) (hw : Wind false (0:Fin n) W)
    (H : Track (vertex n 0) (axis false (0:Fin n)) 1
      (gentle n (4*n*a) ((2*n*b:ℕ):ℝ)) (((2*n*b:ℕ):ℝ)*w n 2) p 0 0 (-1)
      T (((2*n*b:ℕ):ℝ)*w n 2))
    (ht : T+1/2 = gentle n (4*n*a) ((2*n*b:ℕ):ℝ) * (((2*n*b:ℕ):ℝ)*w n 2)) :
    ∀ z, develop p z = fold false (0:Fin n) (z+(W.wind (a,b)).v) := by
  apply end_frames (s:=[(0:Fin n)]) hn hw (fun _ => rfl)
  · apply frame_unique hn (i:=0)
    · simpa [parity] using H.sign
    · have hside := frame_side ([] : List (Fin n)) 0
      change frame [(0:Fin n)] (OrbitMark.side 0) = OrbitMark.side 0 at hside
      rw [hside,H.heading,axis_side]
      simp [turn,rot_apply]
  · rw [show stop false (0:Fin n) = 1 by simp [stop],side_end hn H ht,side_ray hn a hb]

lemma Track.chord_frames (hn : 5 ≤ n) (hb : 0 < b) (hw : Wind true (0:Fin n) W)
    (H : Track (vertex n 0) (axis true (0:Fin n)) (-1)
      (steep n (4*n*a) ((2*n*b:ℕ):ℝ)) (chordX n ((2*n*b:ℕ):ℝ)) p 1 1 1
      T (chordX n ((2*n*b:ℕ):ℝ)))
    (ht : T+co n 1 = steep n (4*n*a) ((2*n*b:ℕ):ℝ) * chordX n ((2*n*b:ℕ):ℝ)) :
    ∀ z, develop p z = fold true (0:Fin n) (z+(W.wind (a,b)).v) := by
  apply end_frames (s:=[]) hn hw (fun _ => rfl)
  · apply frame_unique hn (i:=1)
    · simpa [parity] using H.sign
    · change _ = OrbitMark.side (1:Fin n)
      rw [H.heading,axis,initial,if_pos rfl,turn_comp]
      simp only [Nat.cast_one,one_mul,← two_mul]
      simpa using (Shear.side_next hn 0).symm
  · rw [show stop true (0:Fin n) = 1+1 by simp [stop],chord_end hn H ht,chord_ray hn a hb]
    rfl

end Polygon.Transfer.Shear.Core.Arms
