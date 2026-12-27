import Polygon.CapacitySections
import Polygon.CapacityPanel

/-! The region of integration in a side chart really is the part of the
fixed coordinate rectangle outside the moving convex body, up to the
null graph of the lower section. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set MeasureTheory Filter

variable {a b d : ℝ} {K : Set (ℝ × ℝ)}

def removed (K : Set (ℝ × ℝ)) (a b d : ℝ) :=
  (Ioc a b ×ˢ Ioc (0:ℝ) d) \ K

lemma Sections.ceiling {S : ℕ → Set (ℝ × ℝ)} (h : Sections S)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ d ∈ Ioo (0:ℝ) r, ∀ᶠ i in atTop,
      ∀ x ∈ Icc a b, (x,d) ∈ S i := by
  obtain ⟨r,hr,hr'⟩ := h.inside a ⟨ha,hab.trans hb⟩
  obtain ⟨s,hs,hs'⟩ := h.inside b ⟨ha.trans hab,hb⟩
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro d hd
  filter_upwards [h.convex,hr' _ ⟨hd.1,(lt_min_iff.mp hd.2).1⟩,
    hs' _ ⟨hd.1,(lt_min_iff.mp hd.2).2⟩] with i hv h₁ h₂
  have hseg : Convex ℝ {x | (x,d) ∈ S i} := by
    intro u hu v hv' t s ht hs' hts
    have hh := hv (x := (u,d)) (y := (v,d)) hu hv' ht hs' hts
    change (t • u + s • v,t • d + s • d) ∈ S i at hh
    rw [← add_smul,hts,one_smul] at hh
    exact hh
  have hsub := hseg.segment_subset (x := a) (y := b) h₁ h₂
  rwa [segment_eq_Icc hab.le] at hsub

lemma region_ae (hv : Convex ℝ K) (hc : IsClosed K) (hn : ∀ p ∈ K, 0 ≤ p.2)
    (hF : ContinuousOn (height K) (Icc a b)) (ht : ∀ x ∈ Icc a b, (x,d) ∈ K) :
    region (height K) a b =ᵐ[volume.prod volume] removed K a b d := by
  let F := (Icc a b).piecewise (height K) (fun _ => 0)
  have hm : Measurable F := hF.measurable_piecewise continuousOn_const measurableSet_Icc
  have ha : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.2 ≠ F p.1 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards with x
      rw [ae_iff]
      simp
    exact (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
  filter_upwards [ha] with p hp
  obtain ⟨x,y⟩ := p
  apply propext
  by_cases hx : x ∈ Ioc a b
  · have hx' := Ioc_subset_Icc_self hx
    change y ≠ F x at hp
    rw [show F x = height K x from piecewise_eq_of_mem _ _ _ hx'] at hp
    obtain ⟨hf,_,hfd⟩ := min_height hc hn (ht x hx')
    constructor
    · rintro ⟨_,hy,hy'⟩
      exact ⟨⟨hx,hy,hy'.trans hfd⟩,fun h => hp (le_antisymm hy' (min_height hc hn h).2.2)⟩
    rintro ⟨⟨_,hy,hy'⟩,h⟩
    refine ⟨hx,hy,le_of_not_gt ?_⟩
    intro hl
    have hseg : Convex ℝ {z | (x,z) ∈ K} := by
      intro u hu v hv' t s ht hs hts
      have hh := hv (x := (x,u)) (y := (x,v)) hu hv' ht hs hts
      change (t • x + s • x,t • u + s • v) ∈ K at hh
      rw [← add_smul,hts,one_smul] at hh
      exact hh
    have hsub := hseg.segment_subset (x := height K x) (y := d) hf (ht x hx')
    rw [segment_eq_Icc hfd] at hsub
    exact h (hsub ⟨hl.le,hy'⟩)
  exact ⟨fun h => (hx h.1).elim,fun h => (hx h.1.1).elim⟩

theorem Sections.removed_ae {S : ℕ → Set (ℝ × ℝ)} (h : Sections S)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ d ∈ Ioo (0:ℝ) r, ∀ᶠ i in atTop,
      region (height (S i)) a b =ᵐ[volume.prod volume] removed (S i) a b d := by
  obtain ⟨r,hr,ht⟩ := h.ceiling ha hab hb
  refine ⟨r,hr,fun d hd => ?_⟩
  filter_upwards [h.convex,h.closed,h.inward,h.contact.compact ha hab hb,ht d hd]
    with i hv hc hn hF htop
  exact region_ae hv hc hn hF.1 htop

end Polygon.Capacity.Side
