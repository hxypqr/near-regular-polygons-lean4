import Polygon.OrbitHexWindowExactWitness

/-! # Unit-speed control across all reflections and the cyclic seam -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

namespace HexCurve
open Ray Shear Shear.Billiard

def Speed (v : ℝ) (f : ℝ → Plane) :=
  ∀ s t : ℝ, s ≤ t → dist (f s) (f t) ≤ (t-s)*v

variable {v a : ℝ} {f g : ℝ → Plane}

lemma Speed.join (hf : Speed v f) (hg : Speed v g) (he : f a = g 0) :
    Speed v (glue f g a) := by
  intro s t h
  rcases le_or_gt t a with ht|ht
  · simp only [glue,if_pos ht,if_pos (h.trans ht)]
    exact hf s t h
  rw [glue_right he ht.le]
  rcases le_or_gt s a with hs|hs
  · rw [glue,if_pos hs]
    refine (dist_triangle _ (f a) _).trans ?_
    have hg' := hg 0 (t-a) (by linarith)
    rw [←he] at hg'
    nlinarith [hf s a hs]
  rw [glue_right he hs.le]
  simpa only [sub_sub_sub_cancel_right] using hg (s-a) (t-a) (by linarith)

lemma straight_speed (p v : Plane) : Speed ‖v‖ (line p v) := by
  intro s t h
  rw [line,line,dist_comm,dist_eq_norm,add_sub_add_left_eq_sub,←sub_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]

lemma reflection_speed (v : Plane) (i : Fin 6) : ‖Billiard.reflect 0 i v‖ = ‖v‖ := by
  have h := mirror_dist (by decide : 3 ≤ 6) i (line 0 v 1) 0
  rw [reflect_line] at h
  simpa [line] using h

lemma Recorded.speed {p v q : Plane} {w : List (Fin 6)} (h : Recorded R q w p v a f) :
    f 0 = p ∧ Speed ‖v‖ f := by
  induction w generalizing p v a f with
  | nil =>
    obtain ⟨_,_,rfl⟩ := h
    exact ⟨by simp [line],straight_speed _ _⟩
  | cons i w ih =>
    obtain ⟨s,g,hf,_,hg,rfl⟩ := h
    obtain ⟨he,hs⟩ := ih hg
    rw [reflection_speed] at hs
    exact ⟨by simp [glue,hf.pos.le,line],(straight_speed p v).join hs he.symm⟩

lemma Along.speed {D : Leg 6} (h : Along R D f) : Speed 1 f := by
  obtain ⟨g,hg,rfl⟩ := h
  have hp : 0 < D.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr D.nonzero)
  intro s t h
  have hh := hg.speed.2 _ _ (div_le_div_of_nonneg_right h hp.le)
  change dist _ _ ≤ (t / D.length 0 - s / D.length 0) * D.length 0 at hh
  rw [←sub_div,div_mul_cancel₀ _ hp.ne'] at hh
  simpa only [mul_one] using hh

lemma Follows.speed {D : Circuit 6 3} (h : Follows R D L f) :
    Speed 1 f := by
  obtain ⟨g,hg,rfl⟩ := h.route
  have he (i) : g i 0 = tip (D.legs i).start := by
    obtain ⟨u,hu,he⟩ := hg i
    simp only [he,zero_div,hu.speed.1]
  have hh (i) : g i ((D.legs i).length 0) = tip (D.legs i).finish := by
    obtain ⟨u,hu,he⟩ := hg i
    simp only [he,div_self (D.length_pos i).ne']
    have hw : ∀ (w : List (Fin 6)) (p v q : Plane) (a : ℝ) (f : ℝ → Plane),
        Recorded R q w p v a f → 0 < a ∧ f a = q := by
      intro w
      induction w with
      | nil =>
        rintro p v q a f ⟨hf,hq,rfl⟩
        exact ⟨hf.pos,hq⟩
      | cons i w ih =>
        rintro p v q a f ⟨s,g,hf,_,hk,rfl⟩
        obtain ⟨hp,hq⟩ := ih _ _ _ _ _ hk
        rw [glue,if_neg (by linarith : ¬ a ≤ s)]
        exact ⟨by linarith [hf.pos],hq⟩
    exact (hw _ _ _ _ _ _ hu).2
  have h₀ : g 0 ((D.legs 0).length 0) = g 1 0 := by
    rw [hh,he,show (D.legs 0).finish = (D.legs 1).start from D.joins 1]
  have h₁ : glue (g 0) (g 1) ((D.legs 0).length 0)
      ((D.legs 0).length 0+(D.legs 1).length 0) = g 2 0 := by
    rw [glue_right h₀ (le_add_of_nonneg_right (D.length_pos 1).le),add_sub_cancel_left,hh,he,
      show (D.legs 1).finish = (D.legs 2).start from D.joins 2]
  exact ((hg 0).speed.join (hg 1).speed h₀).join (hg 2).speed h₁

theorem Follows.nonexpanding {D : Circuit 6 3} (h : Follows R D L f) (P : Subdivision hn hR L)
    (s t : ℝ) : dist (sample P f s) (sample P f t) ≤ dist s t := by
  have hv := h.speed.join h.speed (h.chain.finish.trans h.chain.start.symm)
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  unfold sample
  let u := (i.val:ℝ)*P.t
  rcases le_total s t with hs|ht
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs),neg_sub]
    simpa only [add_sub_add_right_eq_sub,mul_one] using
      hv (s+u) (t+u) (by linarith)
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht)]
  simpa only [add_sub_add_right_eq_sub,mul_one] using
    hv (t+u) (s+u) (by linarith)

end HexCurve
end Polygon.Transfer.NormalForm.Sectors

