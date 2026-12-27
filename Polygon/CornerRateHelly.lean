import Polygon.CornerRateExternal

/-! A planar Minkowski sum is represented by any common set of
supporting directions. Helly reduces feasibility of a decomposition
to three constraints. At least one of the two summands contributes
at most one constraint, handled by a single supporting point. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

private lemma one_side {ι : Type} (f : Bool → ι → Set Plane) (b : Bool)
    (h : ∀ i, ∃ x ∈ f b i, ∀ j, x ∈ f (!b) j)
    (h₀ : ∃ x, ∀ j, x ∈ f (!b) j)
    (I : Finset (Bool × ι)) (hi : (I.filter fun i => i.1 = b).card ≤ 1) :
    (⋂ i ∈ I, f i.1 i.2).Nonempty := by
  by_cases he : ∃ p ∈ I, p.1 = b
  · obtain ⟨p,hp,hb⟩ := he
    obtain ⟨x,hx,hx'⟩ := h p.2
    refine ⟨x,mem_iInter₂.mpr fun i him => ?_⟩
    by_cases h' : i.1 = b
    · have hpi : i = p := Finset.card_le_one_iff.mp hi (Finset.mem_filter.mpr ⟨him,h'⟩)
        (Finset.mem_filter.mpr ⟨hp,hb⟩)
      rw [hpi,hb]
      exact hx
    rw [show i.1 = !b from (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ h']
    exact hx' _
  obtain ⟨x,hx⟩ := h₀
  refine ⟨x,mem_iInter₂.mpr fun i him => ?_⟩
  have h' : i.1 ≠ b := fun e => he ⟨i,him,e⟩
  rw [show i.1 = !b from (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ h']
  exact hx _

lemma triple_helly {ι : Type} (f : Bool → ι → Set Plane)
    (hc : ∀ b i, Convex ℝ (f b i)) (hk : ∀ b i, IsCompact (f b i))
    (h : ∀ b i, ∃ x ∈ f b i, ∀ j, x ∈ f (!b) j)
    (h₀ : ∀ b, ∃ x, ∀ j, x ∈ f b j) : ∃ x, ∀ b i, x ∈ f b i := by
  classical
  let F (p : Bool × ι) := f p.1 p.2
  have hh (I : Finset (Bool × ι)) (hi : I.card ≤ Module.finrank ℝ Plane + 1) :
      (⋂ i ∈ I, F i).Nonempty := by
    have hcard := Finset.card_filter_add_card_filter_not (s := I) (fun i => i.1 = true)
    simp only [Bool.not_eq_true] at hcard
    have hi' : I.card ≤ 3 := by simpa [Plane] using hi
    by_cases ht : (I.filter (fun i => i.1 = true)).card ≤ 1
    · exact one_side f true (h _) (h₀ _) I ht
    exact one_side f false (h _) (h₀ _) I (by omega)
  obtain ⟨x,hx⟩ := Convex.helly_theorem_compact' (F:=F) (fun _ => hc _ _)
    (fun _ => hk _ _) hh
  exact ⟨x,fun b i => mem_iInter.mp hx (b,i)⟩

end Polygon.CornerRate
