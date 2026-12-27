import Polygon.OrbitShearRayLeg

/-! Strict determinant signs persist on a neighborhood of the
reference mark. An accepted word on the regular polygon is therefore
also a physical orbit of the nearby marked polygons. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Filter Topology Real OrbitMark
variable {n : ℕ} [NeZero n] {K : Body}

lemma reflected_continuous (hn : 3 ≤ n) (i : Fin n) {v : space n → Plane}
    (hv : ContinuousAt v 0) : ContinuousAt (fun x => reflect x i (v x)) 0 := by
  have hs : ContinuousAt (movedSide i) 0 := by
    rw [funext (movedSide_eq i)]
    exact continuousAt_const.add (delta i).continuous.continuousAt
  have ht : ‖movedSide i 0‖^2 ≠ 0 := by rw [movedSide_zero,side_unit hn];norm_num
  exact ((((continuousAt_const (y := (2:ℝ))).mul (hs.inner hv)).div
    (hs.norm.pow 2) ht).smul hs).sub hv

lemma point_continuous (hn : 3 ≤ n) (i : Fin n) {p : space n → Plane}
    (hp : ContinuousAt p 0) : ContinuousAt (fun x => reflectSide i x (p x)) 0 := by
  have h := (point_smooth (n := n) i).continuousAt
  have hr := reflected_continuous hn i (hp.sub h)
  have he (x : space n) : reflectSide i x (p x) =
      point i x + reflect x i (p x - point i x) := by
    rw [reflectSide,reflect]
    abel
  simp_rw [he]
  exact h.add hr

omit [NeZero n] in
lemma det_continuous {p v : space n → Plane} (hp : ContinuousAt p 0)
    (hv : ContinuousAt v 0) :
    ContinuousAt (fun x => Polygon.Selection.wedge (p x) (v x)) 0 := by
  unfold Polygon.Selection.wedge
  fun_prop

lemma pass_stable (hn : 3 ≤ n) {p v : space n → Plane} (hp : ContinuousAt p 0)
    (hv : ContinuousAt v 0) {w : List (Fin n)} (h : Pass 0 (p 0) (v 0) w) :
    ∀ᶠ x in 𝓝 (0 : space n), Pass x (p x) (v x) w := by
  induction w generalizing p v with
  | nil => exact Eventually.of_forall (fun _ => trivial)
  | cons i w ih =>
    have h₁ := det_continuous (n:=n) hv ((point_smooth (n := n) i).continuousAt.sub hp)
    have h₂ := det_continuous (n:=n) hv ((point_smooth (n := n) (i+1)).continuousAt.sub hp)
    have ht := ih (point_continuous (n:=n) hn i hp) (reflected_continuous (n:=n) hn i hv) h.2
    filter_upwards [ht,h₁.eventually (gt_mem_nhds h.1.1),h₂.eventually (lt_mem_nhds h.1.2)]
      with x hw ha hb
    exact ⟨⟨ha,hb⟩,hw⟩

lemma stable (hn : 3 ≤ n) (hK : Regular n K) (L : Leg n) (he : L.word ≠ [])
    (h : Pass 0 (point L.start 0) (velocity L 0) L.word) :
    ∀ᶠ x in 𝓝 (0 : space n), Trajectory (OrbitFactor.body hn hK x) L x := by
  have hp := (point_smooth (n := n) L.start).continuousAt
  have hv : ContinuousAt (velocity L) 0 :=
    (unfolded_smooth hn L.finish L.word).continuousAt.sub hp
  filter_upwards [nearby hn hK,pass_stable hn hp hv h] with x H hm
  exact (test H L).mpr ⟨hm,fun e => False.elim (he e)⟩

end Polygon.Transfer.Shear.Billiard
