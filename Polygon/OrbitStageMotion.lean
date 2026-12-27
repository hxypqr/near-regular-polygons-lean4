import Polygon.OrbitStageRead
import Polygon.OrbitAbsentFlight

/-! # Short links with two consistent endpoint velocities

The field of directions is not required to be normalized. Distances
are in physical units with a separate conversion factor for the
normalized parameter of an individual arm. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Ray
open HexCurve (glue)
open scoped Fin.CommRing
variable {p q r v u : Plane} {a b c s t : ℝ} {f g V W : ℝ → Plane}


structure Motion (n : ℕ) [NeZero n] (R : Body) (p q : Plane)
    (a b : ℝ) (f V : ℝ → Plane) : Prop where
  pos : 0 < a
  front : ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Ico 0 d, dist p (f u) = u*b ∧
    ∃ z : ℝ, 0 ≤ z ∧ f u - p = z • V u
  back : ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Ico 0 d, dist (f (a-u)) q = u*b ∧
    ∃ z : ℝ, 0 ≤ z ∧ q - f (a-u) = z • V (a-u)
  steps : ∃ d : ℝ, 0 < d ∧ ∀ s t, 0 ≤ s → t ≤ a → s < t → t-s < d →
    f s ∈ interior R.pts → Segment n (f s) (f t) (V s) (V t) ((t-s)*b)

lemma Motion.start (H : Motion n R p q a b f V) : f 0 = p := by
  obtain ⟨d,hd,h⟩ := H.front
  symm
  simpa only [zero_mul,dist_eq_zero] using (h 0 ⟨le_rfl,hd⟩).1

lemma Motion.finish (H : Motion n R p q a b f V) : f a = q := by
  obtain ⟨d,hd,h⟩ := H.back
  simpa only [sub_zero,zero_mul,dist_eq_zero] using (h 0 ⟨le_rfl,hd⟩).1

lemma basic_line (p v : Plane) (h : s ≤ t) :
    Segment n (line p v s) (line p v t) v v ((t-s)*‖v‖) := by
  have hh : line p v t - line p v s = (t-s) • v := by
    rw [line,line,add_sub_add_left_eq_sub,sub_smul]
  exact .inl ⟨HexCurve.exact_length p v h,t-s,t-s,sub_nonneg.mpr h,sub_nonneg.mpr h,hh,hh⟩

lemma begins_line (p v : Plane) (h : 0 ≤ t) : dist p (line p v t) = t * ‖v‖ ∧
    ∃ z : ℝ, 0 ≤ z ∧ line p v t - p = z • v :=
  ⟨by simpa only [line,zero_smul,add_zero,sub_zero] using HexCurve.exact_length p v h,
    t,h,by rw [line,add_sub_cancel_left]⟩

lemma line_motion (ha : 0 < a) (p v : Plane) :
    Motion n R p (line p v a) a ‖v‖ (line p v) (fun _ => v) := by
  refine ⟨ha,⟨1,one_pos,fun _ hu => begins_line _ _ hu.1⟩,⟨1,one_pos,?_⟩,
    ⟨1,one_pos,fun s t _ _ hst _ _ => basic_line _ _ hst.le⟩⟩
  intro u hu
  refine ⟨?_,u,hu.1,?_⟩
  · rw [HexCurve.exact_length _ _ (sub_le_self _ hu.1),sub_sub_cancel]
  rw [line,line,add_sub_add_left_eq_sub,←sub_smul,sub_sub_cancel]

lemma reflection_speed (h₅ : 5 ≤ n) (v : Plane) (i : Fin n) :
    ‖Billiard.reflect 0 i v‖ = ‖v‖ := by
  have h := mirror_dist (Nat.le_trans (by decide : 3 ≤ 5) h₅) i (line 0 v 1) 0
  rw [reflect_line] at h
  simpa [line] using h

lemma reflect_step (h₅ : 5 ≤ n) (hR : Regular n R) {e : Fin n}
    (hp : line p v a ∈ edge 0 e) :
    ∃ d : ℝ, 0 < d ∧ ∀ s t, s ≤ a → a < t → t-s < d →
      Segment n (line p v s) (line (line p v a) (Billiard.reflect 0 e v) (t-a))
        v (Billiard.reflect 0 e v) ((t-s)*‖v‖) := by
  let D := fun z : ℝ × ℝ => (line p v z.1, reflectSide e 0 (line p v z.2))
  have hD : Continuous D := by
    unfold D
    simp_rw [reflect_shift 0 hp]
    unfold line
    fun_prop
  have he := hD.tendsto (a,a)
  rw [show D (a,a) = (line p v a,line p v a) by simp [D,reflect_fixed hp]] at he
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (he.eventually (visibility_near h₅ hR hp))
  refine ⟨d,hd,fun s t hs ht hu => ?_⟩
  have hst := hs.trans ht.le
  rw [←reflect_shift 0 hp]
  refine .inr (.inl ⟨line p v a,e,hp,?_,?_,?_,t-s,t-s,sub_nonneg.mpr hst,
    sub_nonneg.mpr hst,?_,?_⟩)
  · rw [reflect_shift 0 hp,(begins_line _ _ (sub_nonneg.mpr ht.le)).1,reflection_speed h₅]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · exact h (s,t) (by rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,
      Real.dist_eq,abs_lt,abs_lt]; dsimp; constructor <;> constructor <;> linarith)
  · rw [Shear.mirror_twice (Nat.le_trans (by decide : 3 ≤ 5) h₅),dist_comm,
      HexCurve.exact_length _ _ hst]
  · rw [Shear.mirror_twice (Nat.le_trans (by decide : 3 ≤ 5) h₅),line,line,
      add_sub_add_left_eq_sub,sub_smul]
  rw [reflect_shift 0 hp,reflect_shift 0 hp]
  unfold line
  rw [add_sub_add_left_eq_sub,
    ←sub_smul,sub_sub_sub_cancel_right]

end Stage
end Polygon.Transfer.NormalForm.Sectors
