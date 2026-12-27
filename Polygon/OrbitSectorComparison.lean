import Polygon.OrbitSectorInitial
import Polygon.OrbitSectorWall

/-! # The killed semigroup is determined by the interior mean-value law -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel

variable {δ M t : ℝ} {F : ℝ → Plane → ℝ} {x : Plane} {u : ℕ → ℝ} {y : ℕ → Plane}

private lemma Peak.partial (P : Peak δ F M t x u y) {s : ℝ} (hs : 0 < s) (hst : s < t) :
    ∀ᶠ i in atTop, u i - s ∈ Icc (0:ℝ) 1 := by
  filter_upwards [P.tl.eventually (lt_mem_nhds hst)] with i hi
  exact ⟨(sub_pos.mpr hi).le, by linarith [(P.ts i).2]⟩

private lemma Peak.exclude_interior (P : Peak δ F M t x u y)
    (hd : δ ∈ Ioo 0 π) (H : Caloric δ F) (hx : x ∈ cone δ) : False := by
  have ht := P.positive_time hd H
  obtain ⟨C,_,hl⟩ := cone_loss hd hx
  obtain ⟨B,hB⟩ := H.bound
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB t P.time x)
  have he (s : ℝ) (hs : 0 < s) (hst : s < t) :
      M ≤ C*s*B + ‖(Kernel.mean s (F (t-s)) x - F t x)/s‖ := by
    have hu : t-s ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [P.time.2]⟩
    have hr := free_limit_pos H.toEnvelope hu hs (P.tl.sub_const s) P.yl (P.partial hs hst)
    have hj : Tendsto (fun i => F (u i) (y i)) atTop (𝓝 (F t x)) :=
      (H.cont _ P.time x).tendsto.comp (P.tl.prodMk_nhds P.yl)
    have ht' := (((P.tl.sub_const s).const_add 1).const_mul M).add_const (C*s^2*B)
    have hk : M*(1+t) ≤ M*(1+(t-s)) + C*s^2*B + ‖Kernel.mean s (F (t-s)) x - F t x‖ := by
      apply le_of_tendsto_of_tendsto P.limit (ht'.add (hr.sub hj).norm)
      filter_upwards [P.tl.eventually (lt_mem_nhds hst),P.yl.eventually hl,P.partial hs hst]
        with i hi hj' hu'
      have h₁ := (earlier hd H hs hi (P.ts i).2 P.upper (y i)).trans
        (mul_le_of_le_one_left (mul_nonneg P.pos.le (by linarith [hu'.1]))
          (mass_le hd hs (y i)))
      have h₂ := (free_error hd hs (H.spatial hu').measurable (hB _ hu') (y i)).trans
        (mul_le_mul_of_nonneg_right (hj' s hs) hb)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Kernel.mean s (F (u i-s)) (y i)) _).trans
        (add_le_add ?_ le_rfl)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (run δ s (F (u i-s)) (y i)) _).trans
        (add_le_add h₁ h₂)
    rw [norm_div,Real.norm_of_nonneg hs.le]
    apply le_add_of_sub_left_le
    rw [le_div_iff₀ hs]
    linarith
  have hq : Tendsto (fun s => C*s*B + ‖(Kernel.mean s (F (t-s)) x - F t x)/s‖)
      (𝓝[>] 0) (𝓝 0) := by
    have h₁ : Tendsto (fun s => C*s*B) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul C).mul_const B
    simpa using h₁.add (H.step t ⟨ht,P.time.2⟩ x hx).norm
  apply P.pos.not_ge
  apply ge_of_tendsto hq
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with s hs hst using he s hs hst

private lemma Peak.exclude_wall (P : Peak δ F M t x u y)
    (hd : δ ∈ Ioo 0 π) (H : Caloric δ F) (hx : x ∉ cone δ) : False := by
  have ht := P.positive_time hd H
  have hz := H.wall t P.time x (P.wall hx)
  obtain ⟨c,hc,hl⟩ := wall_loss hd hx
  obtain ⟨B,hB⟩ := H.bound
  have he (s : ℝ) (hs : 0 < s) (hst : s < t) :
      M*(1+t) ≤ c * (M*(1+(t-s))) + Kernel.mean s (fun z => ‖F (t-s) z‖) x + ‖F t x‖ := by
    have hu : t-s ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [P.time.2]⟩
    have hr := free_limit_pos H.toEnvelope.abs hu hs (P.tl.sub_const s) P.yl (P.partial hs hst)
    have hj : Tendsto (fun i => F (u i) (y i)) atTop (𝓝 (F t x)) :=
      (H.cont _ P.time x).tendsto.comp (P.tl.prodMk_nhds P.yl)
    have ht' := (((P.tl.sub_const s).const_add 1).const_mul M).const_mul c
    apply le_of_tendsto_of_tendsto P.limit ((ht'.add hr).add hj.norm)
    filter_upwards [P.tl.eventually (lt_mem_nhds hst),P.yl.eventually (hl s hs),P.partial hs hst]
      with i hi hj' hu'
    have h₁ := (earlier hd H hs hi (P.ts i).2 P.upper (y i)).trans
      (mul_le_mul_of_nonneg_right hj' (mul_nonneg P.pos.le (by linarith [hu'.1])))
    have h₂ := run_free δ hs (H.spatial hu').measurable (hB _ hu') (y i)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)
  have hu : Tendsto (fun s : ℝ => t-s) (𝓝[>] 0) (𝓝 t) := by
    simpa using (show Tendsto (fun s => t-s) (𝓝[>] 0) (𝓝 (t-0)) from
      tendsto_const_nhds.sub nhdsWithin_le_nhds)
  have hh : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he' : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with s hs hst using ⟨hs,hst⟩
  have hr := free_limit_zero H.toEnvelope.abs P.time hh (he'.mono fun _ h => h.1) hu
    (tendsto_const_nhds (x:=x)) (he'.mono fun s h => ⟨by linarith [h.2],
      by linarith [h.1,P.time.2]⟩)
  have hm := ((((hu.const_add 1).const_mul M).const_mul c).add hr).add_const ‖F t x‖
  have hg := ge_of_tendsto hm (he'.mono fun s h => he s h.1 h.2)
  simp only [hz,norm_zero,add_zero] at hg
  exact (mul_lt_of_lt_one_left (mul_pos P.pos (by linarith)) hc).not_ge hg

theorem Caloric.solution (H : Caloric δ F) (hd : δ ∈ Ioo 0 π) (ht : t ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ cone δ) : run δ t (F 0) x = F t x := by
  by_contra h
  obtain ⟨M,r,z,u,y,P⟩ := peak H H.escapes ht hx h
  by_cases hz : z ∈ cone δ
  · exact P.exclude_interior hd H hz
  exact P.exclude_wall hd H hz

end CornerRate.Sector
end Polygon
