import Polygon.OrbitShearCoreBand

/-! The fixed nested word at the span-two chord from vertex zero
provides the development used for the two-string specialization. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing Set Filter
variable {n b : ℕ} [NeZero n] {A : Piece n → Prop}

lemma Label.closing (L : Label n A) (D : Development n)
    (h : L.word = D.word) (hc : L.chord = true) (hj : L.j = 0) (u : ℝ) :
    L.form (tau n u) = D.form L.b u := by
  have he : L.exponent (tau n u) = outer n (ratio n L.b) u := by
    rw [Label.exponent,hc]
    rfl
  have hn (a : ℝ) : L.numerator (a,L.b) = D.numerator a L.b := by
    rw [Label.numerator,h,hc,hj,stop,if_pos rfl,zero_add,Development.numerator]
    have h₀ : vertex n (1+1) - vertex n 0 = chordVector n := by
      simp only [chordVector,side,zero_add]
      abel
    have h₁ : read (n:=n) (1+1) - read 0 = chordDelta n := by
      ext x : 1
      change read (1+1) x - read 0 x =
        (read (0+1) x - read 0 x) + (read (1+1) x - read 1 x)
      rw [zero_add]
      abel
    rw [h₀,h₁]
  rw [Label.form,he,hn,Development.form,signedLength,hc]
  simp [X,inv_div,neg_div]

namespace Core

def good (n b : ℕ) := 0 < b ∧ ∃ U : Compression.Target n, Matches true b U

omit [NeZero n] in
lemma many (h₅ : 5 ≤ n) (h₆ : n ≠ 6) :
    {b : ℕ | good n b}.Infinite := by
  intro hf
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨b,hb,hpos,hU⟩ := ((eventually_gt_atTop M).and
    ((eventually_gt_atTop 0).and (targets h₅ h₆ true))).exists
  exact hb.not_ge (hM (show b ∈ {b : ℕ | good n b} from ⟨hpos,hU⟩))

open MeasureTheory

omit [NeZero n] in
lemma angles (h₅ : 5 ≤ n) : ¬ {u : ℝ | tau n u ∈ Ioo 0 π}.Countable := by
  intro h
  have hs : Ioo (0 : ℝ) π ⊆ tau n '' {u : ℝ | tau n u ∈ Ioo 0 π} := by
    intro t ht
    let u := t/(2*π/n)-M n-3/2
    have hu : tau n u = t := by
      rw [tau,show u + M n + 3/2 = t/(2*π/n) by unfold u;ring]
      exact mul_div_cancel₀ t (by positivity)
    exact ⟨u, show tau n u ∈ Ioo 0 π by rwa [hu], hu⟩
  have hz := ((h.image (tau n)).mono hs).measure_zero volume
  rw [Real.volume_Ioo,sub_zero] at hz
  exact (ENNReal.ofReal_pos.mpr pi_pos).ne' hz

def development (h₅ : 5 ≤ n) (h₆ : n ≠ 6) : Development n where
  word := loops h₅ true 0
  untwisted := (balanced h₅ true 0).base
  inside := (fun b : ℕ => (b : ℝ)) '' {b | good n b}
  many := (many h₅ h₆).image (Nat.cast_injective (R := ℝ)).injOn
  positive _ hb := by
    obtain ⟨b,hb,rfl⟩ := hb
    exact Nat.cast_pos.mpr hb.1
  angles _ := {u | tau n u ∈ Ioo 0 π}
  uncountable _ _ := angles h₅
  strip _ _ _ hu := hu

theorem specialize {D : Axis.Atlas n} (P : Axis.Pictures D A)
    (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hR : D.Reflects)
    {U : Compression.Target n} (hm : Matches true b U) (hb : 0 < b) (u : ℝ) :
    (arm P h₅ h₆ hR hm hb 0).form (tau n u) = (development h₅ h₆).form b u :=
  Label.closing _ _ rfl rfl rfl u

theorem transverse_arm {D : Axis.Atlas n} (P : Axis.Pictures D A)
    (hn : 3 ≤ n) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hR : D.Reflects) :
    ∃ (b : ℕ) (u : ℝ) (U : Compression.Target n) (hm : Matches true b U) (hb : 0 < b),
      Mirror.Generic u ∧ tau n u ∈ Ioo 0 π ∧
      (mirrorEdges hn).Transverse
        ((arm P h₅ h₆ hR hm hb 0).form (tau n u) + ∑ c : Fin 2, Family.center hn c u) := by
  let T := development h₅ h₆
  obtain ⟨β,u,hv,ht⟩ := (T.family h₅).transverse hn h₅ h₆
  have hi : β ∈ (fun b : ℕ => (b:ℝ)) '' {b | good n b} := hv.1
  obtain ⟨b,hb,rfl⟩ := hi
  obtain ⟨hp,U,hU⟩ := hb
  refine ⟨b,u,U,hU,hp,hv.2.2,hv.2.1,?_⟩
  rw [specialize P h₅ h₆ hR hU hp]
  exact ht

end Core
end Polygon.Transfer.Shear
