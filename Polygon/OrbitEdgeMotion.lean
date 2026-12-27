import Polygon.OrbitEdgeDevelopment
import Polygon.OrbitEdgeChord

/-! # From fixed-frame derivatives to moving vertex endpoints

For an individual transition, derivatives at fixed points suffice.
The isometry property controls the full error when the joining point
moves. In the closing chord the two endpoint velocities are the reads
of the actual displacement at vertices zero and two.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Module Filter Topology Asymptotics

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {A : Segment V} {F : ℝ → Plane ≃ᵢ Plane} {x : V}

theorem Develops.of_fixed (hb : ∀ p, F 0 p = p + A.v)
    (hd : ∀ p, HasDerivAt (fun t => F t p) (A.α x • J p + A.w x) 0) :
    Develops x A F := by
  refine ⟨hb,fun p v hp => ?_⟩
  let q := fun t : ℝ => p 0 + t • v
  have hq : q 0 = p 0 := by simp [q]
  have he : (fun t => F t (q t)) =
      (fun t => F t (p 0) + t • (F t v - F t 0)) := by
    funext t
    have h := (F t).toRealLinearIsometryEquiv.map_add (p 0) (t • v)
    rw [map_smul,IsometryEquiv.toRealLinearIsometryEquiv_apply,
      IsometryEquiv.toRealLinearIsometryEquiv_apply,
      IsometryEquiv.toRealLinearIsometryEquiv_apply] at h
    unfold q
    rw [← sub_add_cancel (F t (p 0 + t • v)) (F t 0),h]
    abel
  have h₁ : HasDerivAt (fun t => F t (q t)) (v + A.α x • J (p 0) + A.w x) 0 := by
    rw [he]
    have h := (hd (p 0)).add ((hasDerivAt_id' (0:ℝ)).smul ((hd v).sub (hd 0)))
    simp only [Pi.sub_apply,hb,zero_add,add_sub_cancel_right,one_smul,zero_smul] at h
    convert h using 1 <;> first | rfl | abel
  have h₂ : (fun t => F t (p t) - F t (q t)) =o[𝓝 (0:ℝ)] fun t => t - 0 := by
    apply IsLittleO.of_norm_left
    apply hp.isLittleO.norm_left.congr' _ (EventuallyEq.rfl)
    filter_upwards with t
    rw [sub_zero,sub_sub,← dist_eq_norm_sub,← dist_eq_norm_sub,IsometryEquiv.dist_eq]
  apply hasDerivAt_iff_isLittleO.mpr
  apply (h₂.add h₁.isLittleO).congr' _ EventuallyEq.rfl
  filter_upwards with t
  rw [hq]
  abel

variable {n : ℕ} [NeZero n]

def endpoint (x : space n) (i : Fin n) (t : ℝ) := vertex n i + t • read i x

omit [NeZero n] in
theorem endpoint_first (x : space n) (i : Fin n) :
    HasDerivAt (endpoint x i) (read i x) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (read i x)).const_add (vertex n i)
  rw [one_smul] at h
  exact h

omit [NeZero n] in
theorem endpoint_zero (x : space n) (i : Fin n) : endpoint x i 0 = vertex n i := by
  simp [endpoint]

theorem Word.chord_length_square (W : Word ↥(space n))
    (H : Segment ↥(space n) → ℝ → Plane ≃ᵢ Plane) (x : space n)
    (hw : W.compatible H x) (z : ℤ × ℤ) :
    HasDerivAt (fun t => ‖W.travel H z t (endpoint x (1+1) t) - endpoint x 0 t‖^2)
      (2 * (W.eval (z.1,z.2)).numerator (chordVector n) (vertex n (1+1))
        (chordDelta n).toLinearMap x) 0 := by
  have hh : read (1+1) x - read 0 x = (chordDelta n).toLinearMap x := by
    change _ = (read (0+1) x - read 0 x) + (read (1+1) x - read 1 x)
    rw [zero_add]
    abel
  have hd := W.length_square H hw z (endpoint_first x 0) (endpoint_first x (1+1)) _ hh
  have he : vertex n (1+1) - vertex n 0 = chordVector n := by
    simp only [chordVector,side,zero_add]
    abel
  rw [endpoint_zero,endpoint_zero,he] at hd
  exact hd

end Closing
end OrbitMark
end Polygon
