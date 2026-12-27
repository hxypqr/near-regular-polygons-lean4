import Polygon.CornerRateDyadic
import Polygon.CornerRateModulus

/-! From deterministic-time increment reflection to reflection at a
first passage. We compare the two conditional endpoint distributions
on closed half-lines, allowing an arbitrarily small shift. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential

attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

def CellSymmetry (B : Motion L) := ∀ θ t : ℝ, 0 < t → ∀ a b : Time, a ≤ b →
  ∀ S : Set ℝ, MeasurableSet S →
    L.μ (B.cell θ t a b ∩ B.last θ ⁻¹' S) =
      L.μ (B.cell θ t a b ∩ (fun ω => 2*face θ (B.W ω b) - B.last θ ω) ⁻¹' S)

lemma cell_approximation {θ t ε δ : ℝ} {a b : Time} (h : b.val - a.val < δ)
    {ω : Ω} (hw : ω ∈ B.cell θ t a b) (he : B.W ω ∉ exceeds θ ε δ) :
    dist (face θ (B.W ω b)) t ≤ ε := by
  obtain ⟨⟨u,hu,hf⟩,h'⟩ := hw
  have ha : a < u := lt_of_not_ge fun hh => h' ⟨u,hh,hf⟩
  have ha' : face θ (B.W ω a) < t := lt_of_not_ge fun hh => h' ⟨a,le_rfl,hh⟩
  have h₁ : dist b a < δ := by
    change dist b.val a.val < δ
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show a.val ≤ b.val from ha.le.trans hu))]
    exact h
  have h₂ : dist b u < δ := by
    change dist b.val u.val < δ
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show u.val ≤ b.val from hu))]
    exact (sub_le_sub_left (show a.val ≤ u.val from ha.le) b.val).trans_lt h
  have hs : ∀ v, dist b v < δ → dist (face θ (B.W ω b)) (face θ (B.W ω v)) ≤ ε :=
    fun v hv => le_of_not_gt fun hv' => he ⟨b,v,hv,hv'⟩
  have h₃ := hs _ h₁
  have h₄ := hs _ h₂
  rw [Real.dist_eq,abs_le] at h₃ h₄ ⊢
  constructor <;> linarith

namespace CellSymmetry
variable (P : B.CellSymmetry)
include P

lemma cdf_le (θ t : ℝ) (ht : 0 < t) (f : ℝ → ℝ) (hf : Isometry f) (r : ℝ) :
    L.μ (B.cell θ t startTime endpoint ∩ {ω | f (B.last θ ω) ≤ r}) ≤
      L.μ (B.cell θ t startTime endpoint ∩ {ω | f (2*t - B.last θ ω) ≤ r}) := by
  let H := B.cell θ t startTime endpoint
  have hH : MeasurableSet H := B.cell_measurable _ _ _ _
  have hm := B.measurable_last θ
  let V := fun ε : ℝ => {ω | f (2*t - B.last θ ω) ≤ r + ε}
  have hv : ∀ ε, MeasurableSet (V ε) := fun ε =>
    measurableSet_le (hf.continuous.measurable.comp (measurable_const.sub hm)) measurable_const
  refine le_of_shrink (L := L) (fun ε => H ∩ V ε) (fun ε => hH.inter (hv ε)) ?_ ?_ ?_
  · exact fun a b hab ω hω => ⟨hω.1,le_trans hω.2 (add_le_add_right hab r)⟩
  · intro ε hε
    refine B.le_of_exceeds θ (ε/2) (by positivity) H (V ε) hH (hv ε) ?_
    intro δ hδ
    refine B.cell_le θ t ((B.last θ) ⁻¹' (f ⁻¹' Iic r)) _
      (hm (hf.continuous.measurable measurableSet_Iic))
      ((hv ε).union (B.path_measurable (exceeds_open θ _ δ).measurableSet))
      (show 0 < δ/2 by positivity) ?_ _ _ (show (0:ℝ) ≤ 1 by norm_num)
    intro a b hab hlen
    rw [P θ t ht a b hab _ (hf.continuous.measurable measurableSet_Iic)]
    apply measure_mono
    rintro ω ⟨hw,hf'⟩
    refine ⟨hw,?_⟩
    by_cases hex : B.W ω ∈ exceeds θ (ε/2) δ
    · exact Or.inr hex
    left
    have hd := cell_approximation (δ := δ) (by linarith) hw hex
    have h' := hf.dist_eq (2*t - B.last θ ω) (2*face θ (B.W ω b) - B.last θ ω)
    rw [Real.dist_eq,Real.dist_eq] at h'
    rw [Real.dist_eq,abs_le] at hd
    change f (2*face θ (B.W ω b) - B.last θ ω) ≤ r at hf'
    change f (2*t - B.last θ ω) ≤ r + ε
    have h₂ : |f (2*t - B.last θ ω) - f (2*face θ (B.W ω b) - B.last θ ω)| ≤ ε := by
      rw [h',abs_le]
      constructor <;> linarith
    linarith [(abs_le.mp h₂).2]
  · intro ω hω
    refine ⟨(hω 1 one_pos).1,?_⟩
    change f (2*t - B.last θ ω) ≤ r
    apply le_of_forall_pos_le_add
    exact fun ε hε => (hω ε hε).2

end CellSymmetry
end Polygon.CornerRate.Motion
