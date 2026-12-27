import Polygon.CapacityInterior

/-! Positivity on the fixed-depth interior of all moving domains.
Compactness and the Lipschitz bound turn pointwise convergence at
interior points into the required uniform positive lower bound. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set Capacity.Dirichlet
open scoped NNReal

lemma all_radii {P : ℕ → ℝ → Prop} (hm : ∀ k a b, 0 < a → a ≤ b → P k b → P k a)
    (hi : ∀ k, ∃ c : ℝ, 0 < c ∧ P k c) (he : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, P k c) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, P k c := by
  obtain ⟨c,hc,h⟩ := he
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  have ht (m : ℕ) : ∃ d : ℝ, 0 < d ∧ ∀ k < m, P k d := by
    induction m with
    | zero => exact ⟨1,one_pos,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨a,ha,ha'⟩ := ih
      obtain ⟨b,hb,hb'⟩ := hi m
      have hp := lt_min ha hb
      refine ⟨_,hp,?_⟩
      intro k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hh|rfl
      · exact hm k _ a hp (min_le_left _ _) (ha' k hh)
      exact hm _ _ b hp (min_le_right _ _) hb'
  obtain ⟨d,hd,hd'⟩ := ht n
  have hp := lt_min hc hd
  refine ⟨_,hp,?_⟩
  intro k
  rcases lt_or_ge k n with hk|hk
  · exact hm k _ d hp (min_le_right _ _) (hd' k hk)
  exact hm k _ c hp (min_le_left _ _) (hn _ hk)

variable {Q : ℕ → Body} {A R : Body} {L : ℝ≥0} {δ : ℝ}

def Core (K : Body) (δ : ℝ) (p : Plane) := ball p δ ⊆ interior K.pts

lemma limit_core (h : Near Q R) {p : ℕ → Plane} {x : Plane}
    (hp : Tendsto p atTop (𝓝 x)) (hδ : 0 < δ) (hb : ∀ i, Core (Q i) δ (p i)) :
    x ∈ interior R.pts := by
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds x hδ)
  intro y hy
  by_contra hn
  have hd := (R.compact.isClosed.notMem_iff_infDist_pos R.nonempty).mp hn
  have ht : Tendsto (fun i => dist y (p i)) atTop (𝓝 (dist y x)) := tendsto_const_nhds.dist hp
  obtain ⟨i,hi,hi'⟩ := ((h.outside hd).and (ht.eventually_lt_const (mem_ball.mp hy))).exists
  exact lt_irrefl _ ((mem_thickening_iff_infDist_lt R.nonempty).mp (hi (interior_subset (hb i hi'))))

def Lower (K : Body) (δ : ℝ) (f : Plane → ℝ) (m : ℝ) :=
  ∀ p, Core K δ p → m ≤ f p

theorem core_eventual (h : Near Q R) (ha : ∀ k, (Q k).pts ⊆ A.pts)
    {f : ℕ → Plane → ℝ} {g : Plane → ℝ}
    (hl : ∀ k, LipschitzWith L (f k))
    (hf : ∀ k p, p ∈ interior (Q k).pts → 0 < f k p)
    (hg : ∀ p ∈ interior R.pts, g p ≠ 0)
    (hc : ∀ p ∈ interior R.pts, Tendsto (fun k => f k p) atTop (𝓝 (g p))) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, Lower (Q k) δ (f k) c := by
  by_contra he
  have ht (i : ℕ) : ∃ k ≥ i, ∃ p, Core (Q k) δ p ∧ f k p < step i := by
    by_contra! hn
    exact he ⟨step i,step_pos i,eventually_atTop.mpr ⟨i,hn⟩⟩
  choose k hk p hb hp using ht
  have ht' := tendsto_atTop_mono hk tendsto_id
  have hi (i : ℕ) : p i ∈ interior (Q (k i)).pts := hb i (mem_ball_self hδ)
  obtain ⟨x,_,φ,hφ,hx⟩ := A.compact.tendsto_subseq
    (fun i => ha _ (interior_subset (hi i)))
  have hs := ht'.comp hφ.tendsto_atTop
  have hn : Near (Q ∘ k ∘ φ) R := (show Tendsto _ _ _ from h).comp hs
  have hxr := limit_core hn hx hδ (fun i => hb (φ i))
  have hu := (hc x hxr).comp hs
  have hzero : Tendsto (fun i => f (k (φ i)) (p (φ i))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (step_lim.comp hφ.tendsto_atTop)
      (fun i => (hf _ _ (hi _)).le) (fun i => (hp _).le)
  have hd : Tendsto (fun i => dist (f (k (φ i)) (p (φ i))) (f (k (φ i)) x)) atTop (𝓝 0) := by
    have hh := (hx.dist (tendsto_const_nhds (x:=x))).const_mul (L:ℝ)
    simp only [dist_self,mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => dist_nonneg) (fun i => (hl _).dist_le_mul _ _)
  exact hg _ hxr (dist_eq_zero.mp (tendsto_nhds_unique (hzero.dist hu) hd)).symm

end Polygon.Strict.Helm
