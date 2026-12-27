import Polygon.OrbitStageHex

/-! # Short links inside one arm cannot be shielded -/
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


open CornerRate
variable {x y : Plane}

def Ordinary (n : ℕ) [NeZero n] (x y : Plane) (t : ℝ) :=
  dist x y = t ∨ ∃ (p : Plane) (e : Fin n), p ∈ edge 0 e ∧ dist p y ≤ t ∧
    VisibleAt e x y ∧ dist (reflectSide e 0 y) x = t

theorem Ordinary.not_shielded (h₅ : 5 ≤ n) {i : Fin (S.degree+1)}
    (h : Ordinary n x y (elapsed P S i)) (hs : Y.ShortPair Z η) (hη : η ≤ P.radius)
    (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hx : x ∈ Y.A.supports (w (previous i))) (hx' : x ∈ interior R.pts)
    (hy : y ∈ Y.A.supports (w i)) (hy' : y ∈ interior R.pts) : ¬ Y.Shielded Z S w i := by
  intro hS
  have hg := (Tail.Fan.normal_data hn hR).self_of_nhds
  rw [regular_zero _ hR] at hg
  have ht := Y.slot_confined hz (S.label i)
  have hlo : (Y.slotApertures Z S i).lo < elapsed P S i := ht.captures.low
  rcases h with h|⟨p,e,hp,hpy,he,hd⟩
  · exact h.not_lt ((hS.short_ray.self_of_nhds hg x hx hx' y hy hy').trans hlo)
  let j := Y.A.edge (w i)
  obtain ⟨k,_,hk,hw⟩ := he j (chart_side hz hs hη hp hy hpy)
  have hv : visible (readings j x y 0 true) k := hk.trans_lt (sub_lt_self _ (hg.gap _).1)
  obtain ⟨d,V,hl,hV,hh⟩ := hS
  obtain ⟨_,hm⟩ := (hV true).images
  have ha := (hm _ (hh.self_of_nhds x hx y hy true) k hv).2
  have hq := route_eq hg j (obtuse_zero h₅ j) hx' hy' hv
  rw [trail,hw] at hq
  exact hd.not_lt (hq.symm.trans_lt ((ha.trans_lt hl).trans hlo))

variable {u' : List (Fin n)}
open HexCurve (exact_length)
lemma begins (hf : FamilyCurve.Recorded R q u' p v a f) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t = line p v t := by
  cases u' with
  | nil => exact Eventually.of_forall fun _ => congrFun hf.2.2 _
  | cons j l =>
    obtain ⟨s,g,ha,_,_,rfl⟩ := hf
    filter_upwards [eventually_le_nhds ha.pos] with t ht using if_pos ht

def SmallFlights (n : ℕ) [NeZero n] (f : ℝ → Plane) (a b : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ ∀ s t : ℝ, 0 ≤ s → t ≤ a → s ≤ t → t-s < d →
    Ordinary n (f s) (f t) ((t-s)*b)

theorem short (h₅ : 5 ≤ n) (hR : Regular n R) (hf : FamilyCurve.Recorded R q u' p v a f) :
    SmallFlights n f a ‖v‖ := by
  induction u' generalizing p v a f with
  | nil =>
    obtain ⟨_,_,rfl⟩ := hf
    exact ⟨1,one_pos,fun _ _ _ _ h _ => Or.inl (exact_length p v h)⟩
  | cons j l ih =>
    obtain ⟨b,g,hb,hp,hg,rfl⟩ := hf
    obtain ⟨d,hd,h₁⟩ := ih hg
    rw [reflection_speed h₅] at h₁
    have hv : ∀ᶠ z : ℝ × ℝ in 𝓝 (b,b),
        VisibleAt j (line p v z.1) (reflectSide j 0 (line p v z.2)) := by
      let D := fun z : ℝ × ℝ => (line p v z.1, reflectSide j 0 (line p v z.2))
      have hc : Continuous D := by
        unfold D
        simp_rw [reflect_shift 0 hp]
        unfold line
        fun_prop
      have he := hc.tendsto (b,b)
      rw [show D (b,b) = (line p v b,line p v b) by simp [D,reflect_fixed hp]] at he
      exact he.eventually (visibility_near h₅ hR hp)
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp hv
    obtain ⟨k,hk,hk'⟩ := Metric.eventually_nhds_iff_ball.mp (begins hg)
    refine ⟨min d (min r k),by positivity,?_⟩
    intro s t h₀ ht hst h
    rw [lt_min_iff,lt_min_iff] at h
    obtain ⟨h,hr₀,hk₀⟩ := h
    by_cases htb : t ≤ b
    · rw [glue,glue,if_pos htb,if_pos (hst.trans htb)]
      exact .inl (exact_length p v hst)
    rw [show glue (line p v) g b t = g (t-b) from if_neg htb]
    by_cases hsb : s ≤ b
    · have hx := hk' (t-b) (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt];constructor <;> linarith)
      rw [glue,if_pos hsb,hx,←reflect_shift 0 hp]
      refine .inr ⟨line p v b,j,hp,?_,?_,?_⟩
      · rw [reflect_shift 0 hp,(begins_line _ _ (by linarith : 0 ≤ t-b)).1,reflection_speed h₅]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      · exact hr' (s,t) (by rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,
          Real.dist_eq,abs_lt,abs_lt]; dsimp; constructor <;> constructor <;> linarith)
      rw [Shear.mirror_twice (Nat.le_trans (by decide : 3 ≤ 5) h₅),dist_comm,exact_length p v hst]
    rw [glue,if_neg hsb]
    simpa only [sub_sub_sub_cancel_right] using h₁ (s-b) (t-b) (by linarith)
      (by linarith) (by linarith) (by linarith)

theorem along_short (h₅ : 5 ≤ n) (hR : Regular n R) {D : Leg n} (h : FamilyCurve.Along R D f) :
    SmallFlights n f (D.length 0) 1 := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨d,hd,he⟩ := short h₅ hR hg
  have hp : 0 < D.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr D.nonzero)
  refine ⟨d * D.length 0,by positivity,fun s t hs ht hst hu => ?_⟩
  have ha := he (s/D.length 0) (t/D.length 0) (div_nonneg hs hp.le) ((div_le_one hp).mpr ht)
    (div_le_div_of_nonneg_right hst hp.le) (by rw [←sub_div]; exact (div_lt_iff₀ hp).mpr hu)
  change Ordinary n _ _ ((t / D.length 0 - s / D.length 0) * D.length 0) at ha
  rw [←sub_div,div_mul_cancel₀ _ hp.ne'] at ha
  simpa only [mul_one] using ha

end Stage
end Polygon.Transfer.NormalForm.Sectors
