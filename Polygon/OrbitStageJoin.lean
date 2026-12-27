import Polygon.OrbitStageMotion
import Polygon.OrbitStageClock

/-! # A vertex joint and the periodic joint -/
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


theorem Motion.join {j : Fin n}
    (H : Motion n R p (tip j) a 1 f V) (K : Motion n R (tip j) q b 1 g W)
    (hj : tip j ∉ interior R.pts) :
    Motion n R p q (a+b) 1 (glue f g a) (glue V W a) := by
  refine ⟨add_pos H.pos K.pos,?_,?_,?_⟩
  · obtain ⟨d,hd,h⟩ := H.front
    refine ⟨min d a,lt_min hd H.pos,?_⟩
    intro u hu
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu.2
    simp only [glue,if_pos h₂.le]
    exact h u ⟨hu.1,h₁⟩
  · obtain ⟨d,hd,h⟩ := K.back
    refine ⟨min d b,lt_min hd K.pos,?_⟩
    intro u hu
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu.2
    simp only [glue,if_neg (by linarith : ¬a+b-u ≤ a),
      show a+b-u-a = b-u by ring]
    exact h u ⟨hu.1,h₁⟩
  obtain ⟨d,hd,h⟩ := H.steps
  obtain ⟨d',hd',h'⟩ := K.steps
  obtain ⟨r,hr,hr'⟩ := H.back
  obtain ⟨k,hk,hk'⟩ := K.front
  refine ⟨min (min d d') (min r k),by positivity,?_⟩
  intro s t hs ht hst hu hi
  simp only [lt_min_iff] at hu
  by_cases hta : t ≤ a
  · simp only [glue,if_pos hta,if_pos (hst.le.trans hta)] at hi ⊢
    exact h s t hs hta hst hu.1.1 hi
  by_cases hsa : s ≤ a
  · simp only [glue,if_pos hsa,if_neg hta] at hi ⊢
    have hsa' : s < a := by
      refine lt_of_le_of_ne hsa fun he => hj ?_
      rwa [he,H.finish] at hi
    obtain ⟨hx,c,hc,h₁⟩ := hr' (a-s) ⟨sub_nonneg.mpr hsa,by linarith [hu.2.1]⟩
    obtain ⟨hy,d,hd,h₂⟩ := hk' (t-a) ⟨by linarith,by linarith [hu.2.2]⟩
    rw [sub_sub_cancel,mul_one] at hx
    rw [sub_sub_cancel] at h₁
    rw [mul_one] at hy
    refine .inr (.inr ⟨j,?_,?_,c,d,hc,hd,h₁,h₂⟩)
    · rw [hy,mul_one]; linarith
    rw [dist_comm (g (t-a)),hx,hy,mul_one]; ring
  simp only [glue,if_neg hsa,if_neg hta] at hi ⊢
  simpa only [sub_sub_sub_cancel_right] using
    h' (s-a) (t-a) (by linarith) (by linarith) (by linarith)
      (by linarith [hu.1.2]) hi

theorem Motion.loop {j : Fin n} (H : Motion n R (tip j) (tip j) L 1 f V)
    (hj : tip j ∉ interior R.pts) : ∀ᶠ d in 𝓝 (0:ℝ), LocalPath n R L d f := by
  obtain ⟨d,hd,h⟩ := (H.join H hj).steps
  filter_upwards [eventually_lt_nhds hd] with δ hδ
  let W (t : ℝ) := if t = 0 then V L else glue V V L t
  refine ⟨H.finish.trans H.start.symm,W,?_,?_⟩
  · intro t ht
    have h₀ := H.pos
    rcases ht.1.eq_or_lt with h'|h'
    · subst t
      simp [W,glue,h₀.ne']
    simp only [W,if_neg (add_pos h' h₀).ne',if_neg h'.ne',glue,if_pos ht.2,
      if_neg (by linarith : ¬t+L ≤ L),add_sub_cancel_right]
  intro s t hs ht hst hu hi _
  have hs' : s ≠ 0 := by
    intro he
    apply hj
    simpa only [he,glue,if_pos H.pos.le,H.start] using hi
  simp only [W,if_neg hs',if_neg (hs.trans_lt hst).ne']
  simpa only [mul_one] using h s t hs ht hst (hu.trans_lt hδ) hi

end Stage
end Polygon.Transfer.NormalForm.Sectors
