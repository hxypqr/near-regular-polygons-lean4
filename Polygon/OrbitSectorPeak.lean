import Polygon.OrbitSectorCaloric

/-! # Maximizing sequences for the parabolic comparison argument -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel Metric

variable {δ M t : ℝ} {F : ℝ → Plane → ℝ} {x : Plane}

structure Peak (δ : ℝ) (F : ℝ → Plane → ℝ) (M t : ℝ) (x : Plane)
    (u : ℕ → ℝ) (y : ℕ → Plane) : Prop where
  pos : 0 < M
  upper : ∀ r ∈ Ioc (0:ℝ) 1, ∀ z ∈ cone δ, gap δ F r z ≤ M*(1+r)
  ts : ∀ i, u i ∈ Ioc (0:ℝ) 1
  ys : ∀ i, y i ∈ cone δ
  tl : Tendsto u atTop (𝓝 t)
  yl : Tendsto y atTop (𝓝 x)
  limit : Tendsto (fun i => gap δ F (u i) (y i)) atTop (𝓝 (M*(1+t)))

lemma Peak.time {u : ℕ → ℝ} {y : ℕ → Plane} (P : Peak δ F M t x u y) :
    t ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto P.tl (Eventually.of_forall fun i => Ioc_subset_Icc_self (P.ts i))

lemma Peak.wall {u : ℕ → ℝ} {y : ℕ → Plane} (P : Peak δ F M t x u y) (hx : x ∉ cone δ) :
    x ∈ frontier (cone δ) :=
  ⟨mem_closure_of_tendsto P.yl (Eventually.of_forall P.ys),fun h => hx (interior_subset h)⟩

def escapes (δ : ℝ) (F : ℝ → Plane → ℝ) : Prop :=
  ∀ u : ℕ → ℝ, ∀ y : ℕ → Plane, (∀ i, u i ∈ Ioc (0:ℝ) 1) →
    Tendsto (fun i => ‖y i‖) atTop atTop →
    Tendsto (fun i => gap δ F (u i) (y i)) atTop (𝓝 0)

private lemma subseq {u : ℕ → ℝ} {y : ℕ → Plane}
    (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1)
    (hy : ¬ Tendsto (fun i => ‖y i‖) atTop atTop) :
    ∃ t x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 t) ∧
      Tendsto (y ∘ φ) atTop (𝓝 x) := by
  rw [Filter.tendsto_atTop] at hy
  obtain ⟨R,hR⟩ := not_forall.mp hy
  let p := fun i => (u i,y i)
  have hh : ∃ᶠ i in atTop, p i ∈ Icc (0:ℝ) 1 ×ˢ closedBall 0 R := by
    apply Frequently.mono (show ∃ᶠ i in atTop, ‖y i‖ < R from by
      change ¬ ∀ᶠ i in atTop, ¬ ‖y i‖ < R
      simpa only [not_lt] using hR)
    intro i hi
    exact ⟨Ioc_subset_Icc_self (hu i),by simpa [p,mem_closedBall] using hi.le⟩
  obtain ⟨a,_,φ,hφ,hl⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).tendsto_subseq' hh
  exact ⟨a.1,a.2,φ,hφ,(continuous_fst.tendsto a).comp hl,(continuous_snd.tendsto a).comp hl⟩

theorem peak (H : Caloric δ F) (he : escapes δ F)
    (ht : t ∈ Ioc (0:ℝ) 1) (hx : x ∈ cone δ) (h : run δ t (F 0) x ≠ F t x) :
    ∃ M r z u y, Peak δ F M r z u y := by
  let S := {a : ℝ | ∃ s ∈ Ioc (0:ℝ) 1, ∃ y ∈ cone δ, gap δ F s y / (1+s) = a}
  have hm : gap δ F t x / (1+t) ∈ S := ⟨t,ht,x,hx,rfl⟩
  obtain ⟨B,hB⟩ := H.bound
  have h₀ := hB 0 (left_mem_Icc.mpr zero_le_one)
  have hb : BddAbove S := by
    refine ⟨B+B,?_⟩
    rintro _ ⟨s,hs,y,_,rfl⟩
    apply le_trans (div_le_self (norm_nonneg _) (le_add_of_nonneg_right hs.1.le))
    exact (norm_sub_le _ _).trans
      (add_le_add (run_bound hs.1 h₀ y) (hB _ (Ioc_subset_Icc_self hs) y))
  let M := sSup S
  have hp : 0 < M := (div_pos (norm_sub_pos_iff.mpr h) (by linarith [ht.1])).trans_le
    (le_csSup hb hm)
  have hub (r) (hr : r ∈ Ioc (0:ℝ) 1) (z) (hz : z ∈ cone δ) :
      gap δ F r z ≤ M*(1+r) :=
    (div_le_iff₀ (by linarith [hr.1] : 0 < 1+r)).mp (le_csSup hb ⟨r,hr,z,hz,rfl⟩)
  obtain ⟨a,_,ha,ha'⟩ := exists_seq_tendsto_sSup ⟨_,hm⟩ hb
  change ∀ i, ∃ s ∈ Ioc (0:ℝ) 1, ∃ z ∈ cone δ, gap δ F s z / (1+s) = a i at ha'
  choose u hu y hy hxy using ha'
  have hq (i) : gap δ F (u i) (y i) = a i * (1+u i) :=
    (div_eq_iff (by linarith [(hu i).1] : 1+u i ≠ 0)).mp (hxy i)
  have hne : ¬ Tendsto (fun i => ‖y i‖) atTop atTop := by
    intro hl
    have hz := he u y hu hl
    have he' : M ≤ 0 := le_of_tendsto_of_tendsto ha hz (Eventually.of_forall fun i => by
      rw [← hxy i]
      exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (hu i).1.le))
    exact hp.not_ge he'
  obtain ⟨r,z,φ,hφ,ht',hx'⟩ := subseq hu hne
  refine ⟨M,r,z,u ∘ φ,y ∘ φ,hp,hub,fun i => hu _,fun i => hy _,ht',hx',?_⟩
  apply ((ha.comp hφ.tendsto_atTop).mul (ht'.const_add 1)).congr'
  exact Eventually.of_forall fun i => (hq _).symm

end CornerRate.Sector
end Polygon
