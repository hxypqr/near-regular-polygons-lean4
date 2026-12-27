import Polygon.OrbitStageTracking
import Polygon.OrbitUnfoldRegistry

/-! # One short cluster of hits determines the whole period -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold.Registry
open Set MeasureTheory Filter Stage
variable {L d t s a τ : ℝ} {f g : ℝ → ℝ}

def Cluster (L d : ℝ) (f : ℝ → ℝ) :=
  ∃ᵐ t ∂volume.restrict (Icc 0 L), f t ≠ 0 ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 L), f s ≠ 0 → ∃ c, |c| ≤ 2*d ∧ Wrap L t s c

set_option maxHeartbeats 600000
private lemma pivot (hd : 2*d < L) (ht : t ∈ Icc 0 L) (ha : |a| ≤ d) :
    ∃ τ ∈ Icc 0 L, ∀ s ∈ Icc 0 L, ∀ b, |b| ≤ d →
      (Wrap L τ s b ↔ Wrap L t s (b-a)) := by
  rw [abs_le] at ha
  rcases ht with ⟨ht,ht'⟩
  by_cases h : t-a < 0
  · refine ⟨t-a+L,⟨by linarith,by linarith⟩,?_⟩
    rintro s ⟨hs,hs'⟩ b hb
    rw [abs_le] at hb
    unfold Wrap
    constructor <;> rintro (e|e|e) <;> first | left; linarith | right; left; linarith | right; right; linarith
  by_cases h' : L < t-a
  · refine ⟨t-a-L,⟨by linarith,by linarith⟩,?_⟩
    rintro s ⟨hs,hs'⟩ b hb
    rw [abs_le] at hb
    unfold Wrap
    constructor <;> rintro (e|e|e) <;> first | left; linarith | right; left; linarith | right; right; linarith
  refine ⟨t-a,⟨by linarith,by linarith⟩,?_⟩
  intro s _ b _
  unfold Wrap
  constructor <;> rintro (e|e|e) <;> first | left; linarith | right; left; linarith | right; right; linarith

private lemma glue (hd : 2*d < L) (hs : ∀ b, g b ≠ 0 → |b| ≤ d)
    (hf : ∀ b, |b| ≤ d → Wrap L τ s b → f s = g b)
    (hr : f s ≠ 0 → ∃ b, |b| ≤ d ∧ Wrap L τ s b) :
    f s = g (s-τ-L) + g (s-τ) + g (s-τ+L) := by
  have hu (b c : ℝ) (hb : |b| ≤ d) (hc : |c| ≤ d) : c - b < L := by
    rw [abs_le] at hb hc
    linarith
  have hn (b) (hb : ¬ |b| ≤ d) : g b = 0 := not_ne_iff.mp (mt (hs b) hb)
  by_cases h : |s-τ-L| ≤ d
  · rw [hf _ h (Or.inr (Or.inl rfl)),hn (s-τ) (fun e => by linarith [hu _ _ h e,abs_nonneg (s-τ-L)]),
       hn (s-τ+L) (fun e => by linarith [hu _ _ h e,abs_nonneg (s-τ-L)])]
    ring
  rw [hn _ h,zero_add]
  by_cases h' : |s-τ| ≤ d
  · rw [hf _ h' (Or.inl rfl),hn (s-τ+L) (fun e => by linarith [hu _ _ h' e]),add_zero]
  rw [hn _ h',zero_add]
  by_cases h'' : |s-τ+L| ≤ d
  · exact hf _ h'' (Or.inr (Or.inr rfl))
  rw [hn _ h'']
  by_contra he
  obtain ⟨b,hb,rfl|rfl|rfl⟩ := hr he
  · exact h' hb
  · exact h hb
  · exact h'' hb

theorem stitch (hd : 2*d < L) (hs : ∀ b, g b ≠ 0 → |b| ≤ d)
    (hc : Cluster L d f)
    (hm : ∃ a : ℝ → ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 L), f t ≠ 0 →
      |a t| ≤ d ∧ f t = g (a t) ∧ ∀ᵐ s ∂volume.restrict (Icc 0 L),
        (∀ b, |b| ≤ d → Wrap L t s (b-a t) → f s = g b) ∧
        (f s ≠ 0 → ∀ c, |c| ≤ 2*d → Wrap L t s c → a s - a t = c)) :
    Reads L g f := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨t,⟨ht,hc'⟩,h₁,h₂⟩ := (Frequently.and_eventually hc
    ((ae_restrict_mem measurableSet_Icc).and ha)).exists
  obtain ⟨hat,_,h₃⟩ := h₂ ht
  obtain ⟨τ,hτ,hp⟩ := pivot hd h₁ hat
  refine ⟨τ,hτ,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,ha,h₃,hc'] with s h₄ h₅ h₆ h₇
  refine glue hd hs (fun b hb h => h₆.1 _ hb ((hp s h₄ b hb).mp h)) (fun he => ?_)
  obtain ⟨c,hc₁,hc₂⟩ := h₇ he
  have hb := (h₅ he).1
  exact ⟨_,hb,(hp s h₄ _ hb).mpr (by rw [h₆.2 he _ hc₁ hc₂]; exact hc₂)⟩

end Polygon.Transfer.NormalForm.Sectors.Unfold.Registry
