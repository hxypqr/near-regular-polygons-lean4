import Polygon.CornerRateOriented

/-! The cut is a point of the support selected in every finite fan.
The half-open intervals between successive directions partition [0,2π).
This supplies the measurable angular labels for the limiting argument. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric Angles

structure CutFans (P : PlanarLaw) (K : Body) where
  S : Set ℝ
  origin : ℝ
  F : Fans ((fun t => t+origin) '' S)
  recorded : Recorded (P.measure K.pts (figure_body K)) ((fun t => t+origin) '' S)
  concentrated : ∀ᵐ θ ∂(P.surface K).ν, θ ∈ closure (saturate ((fun t => t+origin) '' S))
  starts : ∀ k i, F.angle k i - origin ∈ S
  zero : ∀ k, ∃ i, F.angle k i - origin = 0
  ι : Type
  a : ι → ℝ
  δ : ι → ℝ
  positive : ∀ j, 0 < δ j
  left : ∀ j, 0 ≤ a j
  right : ∀ j, a j + δ j ≤ 2*π
  disjoint : ∀ i j, i ≠ j →
    Disjoint (Ioo (a i) (a i + δ i)) (Ioo (a j) (a j + δ j))
  arcs : S = Ico 0 (2*π) \ (⋃ i, Ioo (a i) (a i + δ i))

namespace CutFans

variable {K : Body} {P : PlanarLaw} (D : CutFans P K)

def start (k) (i : Fin (D.F.count k)) := D.F.angle k i - D.origin
def stop (k) (i : Fin (D.F.count k)) := D.start k i + D.F.gap k i

lemma start_range (k i) : D.start k i ∈ Ico 0 (2*π) := by
  exact (show D.S ⊆ Ico 0 (2*π) by rw [D.arcs]; exact sdiff_subset) (D.starts k i)

lemma longer (k i) : D.start k i < D.stop k i :=
  lt_add_of_pos_right _ ((D.F.order k).gap i).1

lemma stop_le (k i) : D.stop k i ≤ 2*π := by
  obtain ⟨j,hj⟩ := D.zero k
  obtain rfl|h := eq_or_ne i j
  · unfold stop start
    linarith [((D.F.order k).gap i).2,pi_pos]
  obtain ⟨α,hα,h⟩ := (D.F.order k).between i j h
  unfold stop start
  rcases h with h|h <;> linarith [hα.1,pi_pos]

lemma separate (k i j) (h : i ≠ j) (hle : D.start k i ≤ D.start k j) :
    D.stop k i ≤ D.start k j := by
  obtain ⟨α,hα,ha⟩ := (D.F.order k).between i j h
  unfold stop start at *
  rcases ha with ha|ha
  · linarith [hα.1]
  · linarith [hα.2,((D.F.order k).gap ((D.F.order k).next.symm i)).1]

lemma successor (k i) (h : D.stop k i < 2*π) : ∃ j, D.start k j = D.stop k i := by
  let j := (D.F.order k).next i
  refine ⟨j,?_⟩
  have hn := (D.start_range k j).1
  dsimp [stop,start,j] at *
  rcases (D.F.order k).adjacent i with h|h <;> linarith

lemma cover (k) {x : ℝ} (hx : x ∈ Ico 0 (2*π)) :
    ∃ i, x ∈ Ico (D.start k i) (D.stop k i) := by
  let s := Finset.univ.filter (fun i => D.start k i ≤ x)
  obtain ⟨j,hj⟩ := D.zero k
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    unfold start
    rw [hj]
    exact hx.1⟩⟩
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (D.start k) hs
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  by_contra! h
  obtain ⟨l,hl⟩ := D.successor k i (h.trans_lt hx.2)
  have hm' := hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.le.trans h⟩)
  exact (D.longer k i).not_ge (hl.ge.trans hm')

def label (k : ℕ) (x : ℝ) : Fin (D.F.count k) := by
  classical
  exact if hx : x ∈ Ico 0 (2*π) then (D.cover k hx).choose
    else Classical.choice (D.F.order k).nonempty

lemma spec (k) {x : ℝ} (hx : x ∈ Ico 0 (2*π)) :
    x ∈ Ico (D.start k (D.label k x)) (D.stop k (D.label k x)) := by
  rw [label,dif_pos hx]
  exact (D.cover k hx).choose_spec

lemma preimage (k i) : D.label k ⁻¹' {i} ∩ Ico 0 (2*π) = Ico (D.start k i) (D.stop k i) := by
  ext x
  change D.label k x = i ∧ _ ↔ _
  constructor
  · rintro ⟨rfl,hx⟩
    exact D.spec k hx
  intro hi
  have hx : x ∈ Ico 0 (2*π) := Ico_subset_Ico (D.start_range k i).1 (D.stop_le k i) hi
  refine ⟨?_,hx⟩
  by_contra h
  have hj := D.spec k hx
  rcases le_total (D.start k i) (D.start k (D.label k x)) with hle|hle
  · exact hi.2.not_ge ((D.separate k _ _ (Ne.symm h) hle).trans hj.1)
  · exact hj.2.not_ge ((D.separate k _ _ h hle).trans hi.1)

lemma measurable (k : ℕ) : Measurable (D.label k) := by
  classical
  apply measurable_to_countable'
  intro i
  have he : D.label k ⁻¹' {i} = Ico (D.start k i) (D.stop k i) ∪
      (if Classical.choice (D.F.order k).nonempty = i then (Ico 0 (2*π))ᶜ else ∅) := by
    rw [← D.preimage]
    ext x
    by_cases h : x ∈ Ico 0 (2*π)
    · split <;> simp [h]
    · split <;> rename_i h' <;> simp [label,h,h']
  rw [he]
  exact measurableSet_Ico.union (by split <;> simp [measurableSet_Ico.compl])

end CutFans
end Polygon.CornerRate
