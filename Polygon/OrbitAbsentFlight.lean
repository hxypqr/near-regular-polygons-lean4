import Polygon.OrbitAbsentStep

/-! # The ordinary radius on an actual reflected trajectory

The radius is chosen before the mesh. For every logged leg, a short
enough subarc is straight or contains exactly one ordinary impact. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate Shear Shear.Billiard Ray
open scoped Classical
variable {R : Body} {L ℓ : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
namespace HexCurve
variable {p q x y v : Plane} {e j : Fin 6} {f g : ℝ → Plane} {a b d t : ℝ}

variable {u : List (Fin 6)}

lemma Recorded.unique (hf : Recorded R q u p v a f) (hg : Recorded R q u p v a g) : f = g := by
  induction u generalizing p v a f g with
  | nil => exact hf.2.2.trans hg.2.2.symm
  | cons j l ih =>
    obtain ⟨s,f,hf,_,he,rfl⟩ := hf
    obtain ⟨t,g,hg,_,he',rfl⟩ := hg
    cases hf.unique hg
    rw [ih he he']

lemma Recorded.initial (hf : Recorded R q u p v a f) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t = line p v t := by
  cases u with
  | nil => exact Eventually.of_forall fun _ => congrFun hf.2.2 _
  | cons j l =>
    obtain ⟨s,g,ha,_,_,rfl⟩ := hf
    filter_upwards [eventually_le_nhds ha.pos] with t ht using if_pos ht

lemma exact_length (p v : Plane) {s t : ℝ} (hst : s ≤ t) :
    dist (line p v s) (line p v t) = (t-s)*‖v‖ := by
  rw [dist_comm,dist_eq_norm,line,line,add_sub_add_left_eq_sub,←sub_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)]

def SmallFlights (f : ℝ → Plane) (a b : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ ∀ s t : ℝ, 0 ≤ s → t ≤ a → s ≤ t → t-s < d →
    Ordinary (f s) (f t) ((t-s)*b)

theorem Recorded.short (hR : Regular 6 R) (hf : Recorded R q u p v a f) :
    SmallFlights f a ‖v‖ := by
  induction u generalizing p v a f with
  | nil =>
    obtain ⟨_,_,rfl⟩ := hf
    exact ⟨1,one_pos,fun _ _ _ _ h _ => Or.inl (exact_length p v h)⟩
  | cons j l ih =>
    obtain ⟨b,g,hb,hp,hg,rfl⟩ := hf
    obtain ⟨d,hd,h₁⟩ := ih hg
    rw [reflection_speed] at h₁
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
      exact he.eventually (visibility_near hR hp)
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp hv
    obtain ⟨k,hk,hk'⟩ := Metric.eventually_nhds_iff_ball.mp hg.initial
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
      · rw [reflect_shift 0 hp]
        simpa only [line,zero_smul,add_zero,reflection_speed,sub_zero] using
          (exact_length (line p v b) (Billiard.reflect 0 j v) (show 0 ≤ t-b by linarith)).trans_le
            (mul_le_mul_of_nonneg_right (show t-b-0 ≤ t-s by linarith) (norm_nonneg _))
      · rw [Shear.mirror_twice (by decide : 3 ≤ 6),dist_comm,exact_length p v hst]
      exact hr' (s,t) (by rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,
        Real.dist_eq,abs_lt,abs_lt]; dsimp; constructor <;> constructor <;> linarith)
    rw [glue,if_neg hsb]
    simpa only [sub_sub_sub_cancel_right] using h₁ (s-b) (t-b) (by linarith)
      (by linarith) (by linarith) (by linarith)

theorem Along.short (hR : Regular 6 R) {D : Leg 6} (h : Along R D f) :
    SmallFlights f (D.length 0) 1 := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨d,hd,he⟩ := hg.short hR
  have hp : 0 < D.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr D.nonzero)
  refine ⟨d * D.length 0,by positivity,fun s t hs ht hst hu => ?_⟩
  have ha := he (s/D.length 0) (t/D.length 0) (div_nonneg hs hp.le) ((div_le_one hp).mpr ht)
    (div_le_div_of_nonneg_right hst hp.le) (by rw [←sub_div]; exact (div_lt_iff₀ hp).mpr hu)
  change Ordinary _ _ ((t / D.length 0 - s / D.length 0) * D.length 0) at ha
  rw [←sub_div,div_mul_cancel₀ _ hp.ne'] at ha
  simpa only [mul_one] using ha

end HexCurve
end Polygon.Transfer.NormalForm.Sectors
