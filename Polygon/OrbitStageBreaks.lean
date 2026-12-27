import Polygon.OrbitStageOrdinary

/-! # Counting vertex times without any genericity of the cut point -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Ray
open HexCurve (glue)
open scoped Fin.CommRing
variable {p q r v u : Plane} {a b c s t : ℝ} {f g V W : ℝ → Plane}


open FamilyCurve (cycle span Follows sample)

def Breaks (n r : ℕ) [NeZero n] (f : ℝ → Plane) (a : ℝ) : Prop :=
  ∃ Q : Finset ℝ, Q.card ≤ r ∧ a ∈ Q ∧ ∃ d : ℝ, 0 < d ∧
    ∀ s t, 0 ≤ s → t ≤ a → s ≤ t → t-s < d →
      ¬Ordinary n (f s) (f t) (t-s) → ∃ j ∈ Q, j ∈ Ico s t

lemma first_break (hf : SmallFlights n f a 1) : Breaks n 1 f a := by
  obtain ⟨d,hd,h⟩ := hf
  refine ⟨{a},by simp,by simp,d,hd,fun s t hs ht hst hu hn => ?_⟩
  exact False.elim (hn (by simpa only [mul_one] using h _ _ hs ht hst hu))

lemma Breaks.join (hf : Breaks n m f a) (hg : SmallFlights n g b 1) :
    Breaks n (m+1) (glue f g a) (a+b) := by
  obtain ⟨Q,hQ,ha,r,hr,hh⟩ := hf
  obtain ⟨d,hd,h⟩ := hg
  refine ⟨insert (a+b) Q,(Finset.card_insert_le ..).trans (Nat.succ_le_succ hQ),
    Finset.mem_insert_self _ _,min r d,lt_min hr hd,?_⟩
  intro s t hs ht hst hu ho
  by_cases h₁ : t ≤ a
  · rw [glue,glue,if_pos h₁,if_pos (hst.trans h₁)] at ho
    obtain ⟨j,hj,h⟩ := hh s t hs h₁ hst (lt_min_iff.mp hu).1 ho
    exact ⟨j,Finset.mem_insert_of_mem hj,h⟩
  by_cases h₂ : s ≤ a
  · exact ⟨a,Finset.mem_insert_of_mem ha,h₂,lt_of_not_ge h₁⟩
  rw [glue,glue,if_neg h₁,if_neg h₂] at ho
  apply False.elim
  apply ho
  simpa only [sub_sub_sub_cancel_right,mul_one] using
    h (s-a) (t-a) (by linarith) (by linarith) (by linarith)
      (by linarith [(lt_min_iff.mp hu).2])

variable [NeZero m] {σ : ℝ} {D : Circuit n m}

lemma circuit_breaks (h₅ : 5 ≤ n) (hR : Regular n R) (D : Circuit n m)
    (g : Fin m → ℝ → Plane) (hg : ∀ i, FamilyCurve.Along R (D.legs i) (g i))
    (l : ℕ) : Breaks n (l+1) (cycle D g l) (span D (l+1)) := by
  induction l with
  | zero => simpa only [cycle,span,Nat.zero_add,Finset.sum_range_one,Nat.cast_zero]
      using first_break (along_short h₅ hR (hg 0))
  | succ l ih =>
    rw [show span D (l+1+1) = span D (l+1) + (D.legs (↑(l+1) : Fin m)).length 0 by
      exact Finset.sum_range_succ _ _,cycle]
    exact ih.join (along_short h₅ hR (hg _))

lemma breaks (h₅ : 5 ≤ n) (hR : Regular n R) (h : Follows σ R D L f) : Breaks n m f L := by
  have hl := h.length
  obtain ⟨g,hg,rfl⟩ := h.route
  have hV := circuit_breaks h₅ hR D g hg (m-1)
  have hm : 0 < m := NeZero.pos _
  have hml : span D m = L := by
    rw [← hl,totalLength,span]
    exact (Fin.sum_univ_eq_sum_range (fun i => (D.legs (i : Fin m)).length 0) m).symm.trans
      (Finset.sum_congr rfl (fun i _ => by simp))
  rwa [Nat.sub_add_cancel hm,hml] at hV

def CyclicBreaks (n m : ℕ) [NeZero n] (f : ℝ → Plane) (L d : ℝ) : Prop :=
  ∃ Q : Finset ℝ, Q.card ≤ m ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ L+L → t-s < d →
      ¬Ordinary n (glue f f L s) (glue f f L t) (t-s) →
      ∃ j ∈ Q, j ∈ Ico s t ∨ j + L ∈ Ico s t

omit [NeZero m] in
theorem periodic_breaks (hb : Breaks n m f L) :
    ∀ᶠ d in 𝓝 (0:ℝ), CyclicBreaks n m f L d := by
  obtain ⟨Q,hQ,hl,d,hd,h⟩ := hb
  filter_upwards [eventually_lt_nhds hd] with δ hδ
  refine ⟨Q,hQ,?_⟩
  intro s t hs hst ht hu ho
  by_cases ht' : t ≤ L
  · rw [glue,glue,if_pos ht',if_pos (hst.trans ht')] at ho
    obtain ⟨j,hj,he⟩ := h s t hs ht' hst (hu.trans hδ) ho
    exact ⟨j,hj,.inl he⟩
  by_cases hs' : s ≤ L
  · exact ⟨L,hl,.inl ⟨hs',not_le.mp ht'⟩⟩
  rw [glue,glue,if_neg ht',if_neg hs'] at ho
  obtain ⟨j,hj,ha,hb⟩ := h (s-L) (t-L) (by linarith) (by linarith)
    (by linarith) (by linarith) (by simpa only [sub_sub_sub_cancel_right] using ho)
  exact ⟨j,hj,.inr ⟨by linarith,by linarith⟩⟩

end Stage
end Polygon.Transfer.NormalForm.Sectors
