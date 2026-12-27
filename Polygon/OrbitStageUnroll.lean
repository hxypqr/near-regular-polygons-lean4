import Polygon.OrbitStageMotion

/-! # A consistent direction on the full reflected arm -/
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


def Begins (p v : Plane) (f V : ℝ → Plane) :=
  ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ico 0 d, f t = line p v t ∧ V t = v

lemma extend (h₅ : 5 ≤ n) (hR : Regular n R) {i : Fin n}
    (hb : 0 < b) (hp : line p v b ∈ edge 0 i)
    (h : Motion n R (line p v b) q (a-b) ‖Billiard.reflect 0 i v‖ g V)
    (hi : Begins (line p v b) (Billiard.reflect 0 i v) g V) :
    Motion n R p q a ‖v‖ (glue (line p v) g b) (glue (fun _ => v) V b) := by
  rw [reflection_speed h₅] at h
  have hab := h.pos
  refine ⟨by linarith,⟨b,hb,?_⟩,?_,?_⟩
  · intro t ht
    simp only [glue,if_pos ht.2.le]
    exact begins_line p v ht.1
  · obtain ⟨d,hd,hf⟩ := h.back
    refine ⟨min d (a-b),lt_min hd hab,fun u hu => ?_⟩
    obtain ⟨hu₀,hu'⟩ := (lt_min_iff.mp hu.2)
    simp only [glue,if_neg (by linarith : ¬a-u ≤ b),sub_right_comm a u b]
    exact hf u ⟨hu.1,hu₀⟩
  obtain ⟨d,hd,hh⟩ := h.steps
  obtain ⟨r,hr,hr'⟩ := reflect_step h₅ hR hp
  obtain ⟨k,hk,hk'⟩ := hi
  refine ⟨min d (min r k),lt_min hd (lt_min hr hk),?_⟩
  intro s t hs ht hst hu hI
  rw [lt_min_iff,lt_min_iff] at hu
  obtain ⟨hu,hr₀,hk₀⟩ := hu
  by_cases htb : t ≤ b
  · simp only [glue,if_pos htb,if_pos (hst.le.trans htb)]
    exact basic_line _ _ hst.le
  by_cases hsb : s ≤ b
  · obtain ⟨h₁,h₂⟩ := hk' (t-b) ⟨by linarith,by linarith⟩
    simp only [glue,if_neg htb,if_pos hsb,h₁,h₂]
    exact hr' s t hsb (not_le.mp htb) hr₀
  simp only [glue,if_neg hsb,if_neg htb] at hI ⊢
  simpa only [sub_sub_sub_cancel_right] using
    hh (s-b) (t-b) (by linarith) (by linarith) (by linarith) (by linarith) hI

theorem recorded (h₅ : 5 ≤ n) (hR : Regular n R) {w : List (Fin n)}
    (hf : FamilyCurve.Recorded R q w p v a f) :
    ∃ V, Motion n R p q a ‖v‖ f V ∧ Begins p v f V := by
  induction w generalizing p v a f with
  | nil =>
    obtain ⟨hf,rfl,rfl⟩ := hf
    exact ⟨_,line_motion hf.pos _ _,1,one_pos,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons i w ih =>
    obtain ⟨b,g,hb,hp,hg,rfl⟩ := hf
    obtain ⟨V,hm,hi⟩ := ih hg
    refine ⟨_,extend h₅ hR hb.pos hp hm hi,b,hb.pos,?_⟩
    intro t ht
    exact ⟨if_pos ht.2.le,if_pos ht.2.le⟩

/-- Normalize only the clock. The directions still have the
magnitude of the recorded velocity. -/
lemma Motion.speed_one (M : Motion n R p q 1 b f V) (hb : 0 < b) :
    Motion n R p q b 1 (fun t => f (t/b)) (fun t => V (t/b)) := by
  refine ⟨hb,?_,?_,?_⟩
  · obtain ⟨d,hd,h⟩ := M.front
    refine ⟨d*b,mul_pos hd hb,fun t ht => ?_⟩
    simpa only [div_mul_cancel₀ _ hb.ne',mul_one] using
      h (t/b) ⟨div_nonneg ht.1 hb.le,(div_lt_iff₀ hb).mpr ht.2⟩
  · obtain ⟨d,hd,h⟩ := M.back
    refine ⟨d*b,mul_pos hd hb,fun t ht => ?_⟩
    rw [sub_div,div_self hb.ne']
    simpa only [div_mul_cancel₀ _ hb.ne',mul_one] using
      h (t/b) ⟨div_nonneg ht.1 hb.le,(div_lt_iff₀ hb).mpr ht.2⟩
  obtain ⟨d,hd,h⟩ := M.steps
  refine ⟨d*b,mul_pos hd hb,fun s t hs ht hst hu hi => ?_⟩
  have he := h (s/b) (t/b) (div_nonneg hs hb.le) ((div_le_one hb).mpr ht)
    (div_lt_div_of_pos_right hst hb) (by rw [←sub_div]; exact (div_lt_iff₀ hb).mpr hu) hi
  simpa only [←sub_div,div_mul_cancel₀ _ hb.ne',mul_one] using he

theorem along (h₅ : 5 ≤ n) (hR : Regular n R) {A : Leg n} (hf : FamilyCurve.Along R A f) :
    ∃ V, Motion n R (tip A.start) (tip A.finish) (A.length 0) 1 f V := by
  obtain ⟨g,hg,rfl⟩ := hf
  obtain ⟨V,h,_⟩ := recorded h₅ hR hg
  have hp : 0 < A.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr A.nonzero)
  exact ⟨_,h.speed_one hp⟩

end Stage
end Polygon.Transfer.NormalForm.Sectors
