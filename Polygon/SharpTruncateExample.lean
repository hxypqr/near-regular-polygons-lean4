import Polygon.CapacityCornerContact

/-! # Sharper vertices in every regular neighbourhood

Tilt a single supporting normal, preserving every support distance.
The marked turning angle at that vertex increases strictly. -/
noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Tangential Metric Contact
variable {n : ℕ} [NeZero n] {R : Body}

private def perturb (k : ℕ) (i : Fin n) : Plane :=
  ray 1 (CornerRate.normal i + if i = 1 then Polygon.step k else 0)

private lemma perturb_limit (i : Fin n) :
    Tendsto (fun k => perturb k i) atTop (𝓝 (normal n i)) := by
  have h : Continuous (fun t => ray 1 (CornerRate.normal i + t)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop
  by_cases hi : i = 1
  · simp only [perturb,if_pos hi]
    simpa only [Function.comp_def,add_zero] using! (h.tendsto 0).comp step_lim
  · simp only [perturb,if_neg hi,add_zero]
    exact tendsto_const_nhds

private lemma turn_gain (hn : 3 ≤ n) {k : ℕ} (hk : Polygon.step k < π/2) :
    CornerRate.turn n < gap (perturb k : Fin n → Plane) 1 := by
  have hne : (0 : Fin n) ≠ 1 := by
    intro e
    have ht := congrArg Fin.val e
    simp at ht
    omega
  have hz : perturb k (0:Fin n) = normal n 0 := by
    simp only [perturb,if_neg hne,add_zero]
    rfl
  have ht : tilt (0:Fin n) (perturb k (0:Fin n)) = 0 := by
    rw [hz,tilt,base_tangent,zero_div,arctan_zero]
  rw [gap,sub_self,ht,sub_zero,lt_add_iff_pos_right,tilt]
  let a := CornerRate.normal (1:Fin n)
  have hu : perturb k (1:Fin n) = ray 1 (a + Polygon.step k) := by simp [perturb,a]
  rw [hu]
  change 0 < arctan (face (a + π/2) (ray 1 (a + Polygon.step k)) /
    face a (ray 1 (a + Polygon.step k)))
  rw [eval,eval,add_sub_add_left_eq_sub,cos_pi_div_two_sub,
    show a - (a + Polygon.step k) = -Polygon.step k by ring,cos_neg,one_mul,one_mul]
  exact Real.arctan_pos.mpr (div_pos (sin_pos_of_pos_of_lt_pi (step_pos k) (by linarith [pi_pos]))
    (cos_pos_of_mem_Ioo ⟨by linarith [step_pos k,pi_pos],hk⟩))

theorem sharp_model (hn : 3 ≤ n) (hR : Regular n R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Body) (W V : Fin n → Plane) (B : Fin n → ℝ) (r : ℝ) (i : Fin n),
      NGon n P ∧ Polygon.gap P R < ε ∧ Model P W B V r ∧ (n:ℝ)/(n-2) < exponent W i := by
  let W : ℕ → Fin n → Plane := perturb
  let B : ℕ → Fin n → ℝ := fun _ _ => apothem n
  let V := fun k => corners (W k) (B k)
  have hw (i) : Tendsto (fun k => W k i) atTop (𝓝 (normal n i)) := perturb_limit i
  have hb (i) : Tendsto (fun k => B k i) atTop (𝓝 (apothem n)) := tendsto_const_nhds
  obtain ⟨hv,hf⟩ := persistence hw hb (transverse hn) (reference_frame hn)
  obtain ⟨ρ,hρ,hm⟩ := regular_margin hn
  have hp : ∀ᶠ k in atTop, ∀ i, 0 < face (CornerRate.normal i) (W k i) := by
    refine eventually_all.mpr fun i => ?_
    have hh := ((face (CornerRate.normal i)).continuous_of_finiteDimensional.tendsto _).comp (hw i)
    rw [base_face] at hh
    exact hh.eventually (lt_mem_nhds zero_lt_one)
  have hg : ∀ᶠ k in atTop, ∀ i, gap (W k) i ∈ Ioo 0 π :=
    eventually_all.mpr fun i => (gap_limit hw i).eventually
      (isOpen_Ioo.mem_nhds (CornerRate.turn_mem hn))
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h₄ : ∀ᶠ k in atTop, ∀ i, exponent (W k) i ≤ 4 := by
    have hu : (n:ℝ)/(n-2:ℝ) < 4 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    exact eventually_all.mpr fun i =>
      ((exponent_limit hn hw i).eventually (gt_mem_nhds hu)).mono fun _ h' => h'.le
  have hc : ∀ᶠ k in atTop, ∀ i, dist (V k i) (vertex n i) < ε/2 :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hv i) _ (half_pos hε)
  obtain ⟨k,hk,hp',hg',h₄',hm',hc',hs⟩ :=
    (hf.and (hp.and (hg.and (h₄.and ((margin_limit hw hv hb hm).and (hc.and
      (step_lim.eventually (gt_mem_nhds (half_pos pi_pos))))))))).exists
  have hu (i) : ‖W k i‖ = 1 := ray_norm zero_le_one _
  have ha := (geom hn).2.2.2
  let D : Body := ⟨closedBall 0 (apothem n), isCompact_closedBall _ _,
    convex_closedBall _ _, ⟨0,ball_subset_interior_closedBall (mem_ball_self ha)⟩⟩
  have hd : D.pts ⊆ region (W k) (B k) := by
    intro x hx i
    exact (bound _ x (hu i)).trans (by simpa [dist_zero_right] using mem_closedBall.mp hx)
  obtain ⟨P,hp₀,hP⟩ := hk.polygon hn hd
  refine ⟨P,W k,V k,B k,ρ,1,hP,?_,⟨hn,hρ,hk,hp₀,hu,fun i => lift (hu i) (hp' i),hm',hg',h₄'⟩,?_⟩
  · apply lt_of_le_of_lt (gap_le P R (IsometryEquiv.refl Plane))
    change hausdorffDist (id '' P.pts) R.pts < ε
    rw [image_id,hp₀,hk.hull hn,hR.2]
    exact (hull_bound _ _ (half_pos hε).le (fun i => (hc' i).le)).trans_lt (half_lt_self hε)
  · have ht := sub_pos.mpr (CornerRate.turn_mem hn).2
    have he : π / (π - CornerRate.turn n) = (n:ℝ)/(n-2:ℝ) := by
      rw [div_eq_div_iff ht.ne' (by linarith),mul_sub,mul_sub,CornerRate.turn_mul hn]
      ring
    rw [← he,exponent]
    exact div_lt_div_of_pos_left pi_pos (sub_pos.mpr (hg' 1).2)
      (sub_lt_sub_left (turn_gain hn hs) _)

end Polygon.Capacity.Corner

