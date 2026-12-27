import Polygon.OrbitShearRayLabel
import Polygon.OrbitShearRecovery

/-! Physical uniqueness from a launch angle. The trajectory enters
the strict inner half-plane at its initial edge. This removes the
sign ambiguity in the perpendicular component of its direction. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark Transfer.Ray Set
variable {n : ℕ} [NeZero n] {K : Body}

lemma Trip.enters {x : space n} {p q v : Plane} {t : ℝ} {w : List (Fin n)}
    (h : Trip x K q p v t w) : ∃ s : ℝ, 0 < s ∧ line p v s ∈ interior K.pts := by
  have hf : ∃ z, Flight K p v z := by
    cases h with
    | stop hf _ _ => exact ⟨_,hf⟩
    | step hf _ _ => exact ⟨_,hf⟩
  obtain ⟨z,hz⟩ := hf
  exact ⟨z/2,half_pos hz.pos,hz.inside _ ⟨half_pos hz.pos,half_lt_self hz.pos⟩⟩

lemma inward (hn : 5 ≤ n) (hK : Regular n K) {L : Leg n} (h : Trajectory K L 0) :
    0 < inner ℝ (J (side L.start)) (outgoing L) := by
  let i := L.start
  have H := regular (show 3 ≤ n by omega) hK
  obtain ⟨s,hs,hp⟩ := Trip.enters h
  have hh := (H.strict _).mp hp i
  change face 0 i (line (point i 0) (outgoing L) s) < 1 at hh
  rw [line,map_add,map_smul,smul_eq_mul,(H.ends i).1] at hh
  have hl : face 0 i (outgoing L) < 0 := by
    by_contra! hh'
    linarith [mul_nonneg hs.le hh']
  have ho : 0 < Polygon.Selection.wedge (point i 0) (point (i+1) 0) :=
    H.oriented.orientation i
  rw [orientation 0 (point i 0),div_lt_iff₀ ho,zero_mul,sub_self] at hl
  change 0 < inner ℝ (Polygon.Selection.turn (side i)) (outgoing L)
  rw [Polygon.Selection.inner_turn,side]
  rw [point_zero,point_zero] at hl
  simp [Polygon.Selection.wedge] at hl ⊢
  linarith

lemma split_norm (e p : Plane) (he : ‖e‖ = 1) :
    (inner ℝ e p)^2+(inner ℝ (J e) p)^2 = ‖p‖^2 := by
  have h := congrArg (fun z => inner ℝ z p) (resolve_frame e p)
  simp only [inner_add_left,real_inner_smul_left,he,one_pow,one_mul,
    real_inner_self_eq_norm_sq] at h
  simpa only [sq] using h

lemma launch_unique (hn : 5 ≤ n) (hK : Regular n K) {L M : Leg n}
    (hl : Trajectory K L 0) (hm : Trajectory K M 0)
    (hs : L.start = M.start) (hd : L.length 0 = M.length 0)
    (ha : inner ℝ (side L.start) (outgoing L) =
      inner ℝ (side M.start) (outgoing M)) : L = M := by
  have H := regular (show 3 ≤ n by omega) hK
  apply unique H ((test H _).mp hl) ((test H _).mp hm) hs
  change outgoing L = outgoing M
  have hx := inward hn hK hl
  rw [hs] at ha hx
  let e := side M.start
  have he : ‖e‖ = 1 := side_unit (by omega) _
  have hy : inner ℝ (J e) (outgoing L) = inner ℝ (J e) (outgoing M) := by
    apply (sq_eq_sq₀ hx.le (inward hn hK hm).le).mp
    have h₁ := split_norm e (outgoing L) he
    have h₂ := split_norm e (outgoing M) he
    change ‖outgoing L‖ = ‖outgoing M‖ at hd
    change inner ℝ e _ = inner ℝ e _ at ha
    rw [ha,hd] at h₁
    exact add_left_cancel (h₁.trans h₂.symm)
  have ha' : inner ℝ e (outgoing L) = inner ℝ e (outgoing M) := ha
  have h₁ := resolve_frame e (outgoing L)
  have h₂ := resolve_frame e (outgoing M)
  rw [he,one_pow,one_smul,ha',hy] at h₁
  rw [he,one_pow,one_smul] at h₂
  exact h₁.symm.trans h₂

end Polygon.Transfer.Shear.Billiard
