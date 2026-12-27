import Polygon.HeatSpectrumNecessary

/-! # Complete low-order inverse stability for separate and pooled data -/
noncomputable section
namespace Polygon
open Set Metric
variable {n m : ℕ} {R : Body} {α b : ℝ}

def SpectralAt (n : ℕ) (R : Body) (J : ℕ) (α : ℝ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ P K, NGon n P → gap P R < r →
    ∀ δ, 0 ≤ δ → δ ≤ r → Matches P K J δ → gap P K ≤ C * δ ^ α

def ExactRange (n : ℕ) (R : Body) (m : ℕ) (b c : ℝ) : Prop :=
  ∃ t : Fin m → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∃ J : ℕ, 0 < J ∧ ∀ α : ℝ, 0 < α →
      (GlobalConvexHeat n R t α ↔ α < c) ∧ (SpectralAt n R J α ↔ α < c) ∧
      (Pooled n R t J α ↔ α < c)

theorem FixedObservations.low_range (hn : 3 ≤ n) (hl : n ≤ 4) (hR : Regular n R)
    (H : FixedObservations n R m b) :
    ExactRange n R m b (((n:ℝ)-2)/(2*n)) := by
  obtain ⟨t,hi,ht,J,hJ,he⟩ := H
  refine ⟨t,hi,ht,J,hJ,fun α ha => ?_⟩
  have both (hu : α < ((n:ℝ)-2)/(2*n)) :
      GlobalConvexHeat n R t α ∧ SpectralAt n R J α := by
    obtain ⟨r,C,hr,hC,h⟩ := he α (low_exponent hn hl ha hu)
    refine ⟨⟨r,C,hr,hC,?_⟩,⟨r,C,hr,hC,?_⟩⟩
    · intro P K hp hx δ hd hu hh
      have hd' := (pi_norm_le_iff_of_nonneg hd).mp hh
      obtain ⟨e,he'⟩ := h P K hp hx δ hd hu (.inl (fun i => by
        simpa only [Real.norm_eq_abs] using hd' i))
      exact (gap_le P K e).trans he'
    · intro P K hp hx δ hd hu hh
      obtain ⟨e,he'⟩ := h P K hp hx δ hd hu (.inr hh)
      exact (gap_le P K e).trans he'
  have hH : GlobalConvexHeat n R t α → Pooled n R t J α := by
    rintro ⟨r,C,hr,hC,h⟩
    exact ⟨r,C,hr,hC,fun P K hp hx _ δ hd hu _ => h P K hp hx δ hd hu⟩
  have hS : SpectralAt n R J α → Pooled n R t J α := by
    rintro ⟨r,C,hr,hC,h⟩
    exact ⟨r,C,hr,hC,fun P K hp hx _ δ hd hu hs _ => h P K hp hx δ hd hu hs⟩
  have hN := pooled_necessary hn hR (t:=t) (J:=J) (α:=α) (fun i => (ht i).1)
  exact ⟨⟨fun h => hN (hH h),fun h => (both h).1⟩,⟨fun h => hN (hS h),fun h => (both h).2⟩,
    ⟨hN,fun h => hH (both h).1⟩⟩

theorem triangle_exact_range (hR : Regular 3 R) (hb : 0 < b) :
    ExactRange 3 R 10 b (1/6) := by
  convert (triangle_fixed hR hb).low_range (by decide) (by decide) hR using 1
  norm_num

theorem square_exact_range (hR : Regular 4 R) (hb : 0 < b) :
    ExactRange 4 R 14 b (1/4) := by
  convert (square_fixed hR hb).low_range (by decide) (by decide) hR using 1
  norm_num

theorem low_spectrum_iff [NeZero n] (hn : 3 ≤ n) (hl : n ≤ 4) (hR : Regular n R) (ha : 0 < α) :
    Stability n R α ↔ α < ((n:ℝ)-2)/(2*n) :=
  ⟨fun h => lt_of_not_ge fun hu => finite_corner_obstruction hn hR hu h,
    fun hu => (low_order_inverse hn hR hl).2 _ (low_exponent hn hl ha hu)⟩

end Polygon

