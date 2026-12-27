import Polygon.OrbitSquareWeightedRing

/-! # Uniqueness from the fourth-order limits -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Filter Topology

lemma fourth_limit {f R : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ t : ℝ, f t = t^2*a + t^4*b + t^6*R t)
    (hc : Continuous R)
    (hl : Tendsto (fun t => f t / t^4) (𝓝[≠] 0) (𝓝 c)) :
    a = 0 ∧ b = c := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto R (𝓝[≠] 0) (𝓝 (R 0)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun t : ℝ => t^2 * (f t / t^4)) (𝓝[≠] 0) (𝓝 a) := by
    have h₁ : Tendsto (fun t : ℝ => a + t^2*b + t^4*R t) (𝓝[≠] 0) (𝓝 a) := by
      simpa using (tendsto_const_nhds (x:=a) |>.add
        ((ht.pow 2).mul (tendsto_const_nhds (x:=b)))).add ((ht.pow 4).mul hr)
    apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have ht₀ : t ≠ 0 := ht'
    simp only [h]
    field_simp
  have hz : a = 0 := by simpa using tendsto_nhds_unique ha ((ht.pow 2).mul hl)
  refine ⟨hz,?_⟩
  have hb : Tendsto (fun t : ℝ => b + t^2 * R t) (𝓝[≠] 0) (𝓝 b) := by
    simpa using (tendsto_const_nhds (x:=b)).add ((ht.pow 2).mul hr)
  refine tendsto_nhds_unique (hb.congr' ?_) hl
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht₀ : t ≠ 0 := ht'
  simp only [h,hz]
  field_simp
  ring

def Test (f : Slice → ℝ) (G : Params → ℝ) :=
  ∀ x, Tendsto (fun t => f (paths x t) / t^4) (𝓝[≠] 0) (𝓝 (G x))

lemma Expansion.limit {f : Slice → ℝ} {r : Square.Row} {G : Params → ℝ}
    (hf : Expansion f r) (h₀ : f 0 = 0) (hl : Test f G) :
    r 0 = 0 ∧ r 1 = 0 ∧ ∃ a b c, ∀ x, high r x + residual a b c x = G x := by
  obtain ⟨a,b,c,hf⟩ := hf
  have h (x : Params) : low r x = 0 ∧ high r x + residual a b c x = G x := by
    obtain ⟨R,hc,he⟩ := hf x
    simp only [h₀,zero_add] at he
    exact fourth_limit he hc (hl x)
  refine ⟨?_,?_,a,b,c,fun x => (h x).2⟩
  · simpa [low,w] using (h ![1,0,0,0,0]).1
  · simpa [low,w] using (h ![0,0,0,1,0]).1

lemma identify {r s : Square.Row} {c d' : ℝ}
    (h₀ : r 0 = s 0) (h₁ : r 1 = s 1)
    (he : ∀ x : Params, x 0 = 0 → high r x + c*w x^2 = high s x + d'*w x^2) :
    r = s := by
  have e₂ := he ![0,1,0,0,0] rfl
  have e₅ := he ![0,0,1,0,0] rfl
  have ec := he ![0,0,0,1,1] rfl
  have e₄ := he ![0,0,0,1,0] rfl
  have e₃ := he ![0,1,0,1,0] rfl
  have e₆ := he ![0,0,1,1,1] rfl
  simp [high,d,w] at e₂ e₅ ec e₄ e₃ e₆
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact e₂
  · change r 3 = s 3
    linarith
  · change r 4 = s 4
    linarith
  · exact e₅
  · change r 6 = s 6
    linarith

variable {ι : Type} [Fintype ι]

theorem project (A : Invariants 4 ι) {f : Slice → ℝ} {s : Square.Row} {G : Params → ℝ}
    (hf : f ∈ Algebra.adjoin ℝ (Set.range generators))
    (h₀ : f 0 = 0) (hl : Test f G) (hs : s 0 = 0 ∧ s 1 = 0)
    (hg : ∃ c, ∀ x : Params, x 0 = 0 → G x = high s x + c * w x ^ 2) :
    A.projection.project f = rowEquiv A s := by
  obtain ⟨r,he,hr⟩ := expansion A hf
  obtain ⟨h₁,h₂,a,b,c,h⟩ := he.limit h₀ hl
  obtain ⟨c',hc⟩ := hg
  refine hr.trans (congrArg (rowEquiv A) (identify (c:=c) (d':=c')
    (h₁.trans hs.1.symm) (h₂.trans hs.2.symm) ?_))
  intro x hx
  simpa [residual,hx] using (h x).trans (hc x hx)

end Polygon.OrbitFactor.Quad.Weighted
