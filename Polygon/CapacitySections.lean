import Polygon.CapacityNormalize

/-! The physical contact graph is the lower edge of a moving closed
convex set in the side coordinates. Convexity and uniform shrinking on
interior intervals follow from the geometric contact data. -/
noncomputable section
namespace Polygon.Capacity.Side
open Filter Set
open scoped Topology

def height (K : Set (ℝ × ℝ)) (x : ℝ) := sInf {y | (x,y) ∈ K}

lemma min_height {K : Set (ℝ × ℝ)} (hc : IsClosed K)
    (hn : ∀ p ∈ K, 0 ≤ p.2) {x y : ℝ} (hy : (x,y) ∈ K) :
    (x,height K x) ∈ K ∧ height K x ∈ Icc 0 y := by
  have hb : BddBelow {z | (x,z) ∈ K} := ⟨0,fun z hz => hn _ hz⟩
  have hcl : IsClosed {z | (x,z) ∈ K} :=
    hc.preimage (continuous_const.prodMk continuous_id)
  have hm : (x,height K x) ∈ K := hcl.csInf_mem ⟨y,hy⟩ hb
  exact ⟨hm,hn _ hm,csInf_le hb hy⟩

/-- In the local side frame the line y = 0 supports the inner body.
Short inward normal segments have each fixed interior point eventually
inside the moving bodies. -/
structure Sections (K : ℕ → Set (ℝ × ℝ)) : Prop where
  convex : ∀ᶠ i in atTop, Convex ℝ (K i)
  closed : ∀ᶠ i in atTop, IsClosed (K i)
  inward : ∀ᶠ i in atTop, ∀ p ∈ K i, 0 ≤ p.2
  meets : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 edge) ∧ ∀ᶠ i in atTop, (c i,0) ∈ K i
  inside : ∀ x ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, 0 < d ∧
    ∀ y ∈ Ioo (0:ℝ) d, ∀ᶠ i in atTop, (x,y) ∈ K i

namespace Sections
variable {K : ℕ → Set (ℝ × ℝ)} {a b : ℝ}

lemma across (h : Sections K) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ Icc a b, (x,height (K i) x) ∈ K i ∧
      height (K i) x ∈ Ico 0 ε := by
  obtain ⟨r,hr,hr'⟩ := h.inside a ⟨ha,hab.trans hb⟩
  obtain ⟨s,hs,hs'⟩ := h.inside b ⟨ha.trans hab,hb⟩
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min he (lt_min hr hs))
  rw [lt_min_iff,lt_min_iff] at hy'
  filter_upwards [h.closed,h.convex,h.inward,hr' _ ⟨hy,hy'.2.1⟩,hs' _ ⟨hy,hy'.2.2⟩]
    with i hc hv hn h₁ h₂
  have hseg : Convex ℝ {x | (x,y) ∈ K i} := by
    intro u hu v hv' t s ht hs' hts
    have hh := hv (x := (u,y)) (y := (v,y)) hu hv' ht hs' hts
    change (t • u + s • v,t • y + s • y) ∈ K i at hh
    rw [← add_smul,hts,one_smul] at hh
    exact hh
  have hsub := hseg.segment_subset (x := a) (y := b) h₁ h₂
  rw [segment_eq_Icc hab.le] at hsub
  intro x hx
  obtain ⟨hm,hl,hu⟩ := min_height hc hn (x := x) (y := y) (hsub hx)
  exact ⟨hm,hl,hu.trans_lt hy'.1⟩

theorem thin (h : Sections K) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    TendstoUniformlyOn (fun i => height (K i)) (fun _ => 0) atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [h.across ha hab hb he] with i hi
  intro x hx
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (hi x hx).2.1]
  exact (hi x hx).2.2

theorem contact (h : Sections K) : Contact (fun i => height (K i)) where
  interior := by
    intro r hr hre
    have ha : 0 < edge-r := sub_pos.mpr hre
    have hb : edge+r < 1 := by unfold edge at hre ⊢; linarith
    filter_upwards [h.across ha (by linarith) hb zero_lt_one,h.closed,h.convex,h.inward]
      with i hi hc hv hn
    refine ⟨⟨convex_Icc ..,?_⟩,fun x hx => (hi x hx).2.1⟩
    intro x hx y hy t s ht hs hts
    have hm := hv (hi x hx).1 (hi y hy).1 ht hs hts
    exact (min_height hc hn (x := t • x+s • y)
      (y := t • height (K i) x+s • height (K i) y) hm).2.2
  touch := by
    obtain ⟨c,hc,ht⟩ := h.meets
    refine ⟨c,hc,?_⟩
    filter_upwards [ht,h.closed,h.inward] with i hi hcl hn
    exact le_antisymm (min_height hcl hn hi).2.2 (min_height hcl hn hi).2.1

end Sections
end Polygon.Capacity.Side
