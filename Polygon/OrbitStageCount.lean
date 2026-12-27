import Polygon.OrbitStageBreaks

/-! # Actual passages are never overfull -/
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


open FamilyCurve (sample Follows)
variable [NeZero m] {σ d : ℝ} {D : Circuit n m}
    {E : Finset (Fin (P.n+1))}

private lemma unique_time {a b c d s u L : ℝ}
    (ha : u ≤ a) (hb : b ≤ u+L) (_hc : u ≤ c) (hd : d ≤ u+L)
    (h : b ≤ c)
    (h₁ : s ∈ Ico a b ∨ s+L ∈ Ico a b)
    (h₂ : s ∈ Ico c d ∨ s+L ∈ Ico c d) : False := by
  rcases h₁ with ⟨h₁,h₁'⟩|⟨h₁,h₁'⟩ <;> rcases h₂ with ⟨h₂,h₂'⟩|⟨h₂,h₂'⟩ <;> linarith

theorem CyclicBreaks.not_overfull (h₅ : 5 ≤ n) (H : CyclicBreaks n m f L d)
    (hshort : Y.ShortPair Z η) (hη : η ≤ P.radius) (hf : Follows σ R D L f)
    (hP : P.t+P.t < d) (A : Synced E S) (ht : t ∈ Icc 0 L)
    (hx : ∀ i, observe A (sample P f t) i ∈ Y.A.supports (w i))
    (hy : ∀ i, observe A (sample P f t) i ∈ interior R.pts) :
    ¬Y.Overfull Z S w m := by
  rintro ⟨l,hm,B,hB,hs,_,hz⟩
  obtain ⟨u,hu,he⟩ := unwrap A (hf.chain.finish.trans hf.chain.start.symm) ht
  obtain ⟨Q,hQ,hq⟩ := H
  let a i := finish P S u i - elapsed P S i
  let b i := finish P S u i
  have ha (i) : u ≤ a i := start_ge u i
  have hb (i) : b i ≤ u+L := finish_le u i
  have hbad (i) (hi : i ∈ B) : ∃ j : ↥Q, j.val ∈ Ico (a i) (b i) ∨ j.val+L ∈ Ico (a i) (b i) := by
    have h₀ : b i-a i = elapsed P S i := sub_sub_cancel _ _
    have h₁ : 0 < elapsed P S i := elapsed_pos S i
    have h₂ : elapsed P S i < d := by
      unfold elapsed TimeSlot.instant
      split <;> linarith [P.pos]
    refine (show ∃ j ∈ Q, j ∈ Ico (a i) (b i) ∨ j+L ∈ Ico (a i) (b i) from ?_).elim
      (fun j hj => ⟨⟨j,hj.1⟩,hj.2⟩)
    refine hq _ _ (hu.1.trans (ha i)) (by linarith) (by linarith [hb i,hu.2])
      (h₀.trans_lt h₂) ?_
    rw [h₀,show glue f f L (a i) = _ from (he i).2.symm,
      show glue f f L (b i) = _ from (he i).1.symm]
    exact fun h => h.not_shielded h₅ hshort hη hz (hx _) (hy _) (hx _) (hy _) (hs i hi)
  choose g hg using fun i : ↥B => hbad _ i.property
  have hin : Function.Injective g := by
    intro i j h
    have hj := hg j
    rw [← h] at hj
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · exact False.elim (unique_time (ha i.val) (hb i.val) (ha j.val) (hb j.val)
        (disjoint_times u hij) (hg i) hj)
    · exact Subtype.ext hij
    exact False.elim (unique_time (ha j.val) (hb j.val) (ha i.val) (hb i.val)
      (disjoint_times u hij) hj (hg i))
  have hc := Fintype.card_le_of_injective g hin
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  omega


theorem uniform_breaks (h₅ : 5 ≤ n) (hR : Regular n R) (D : Circuit n m) (L : ℝ) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ σ f, Follows σ R D L f → CyclicBreaks n m f L d := by
  by_cases h : ∃ σ f, Follows σ R D L f
  · obtain ⟨σ,f,h⟩ := h
    filter_upwards [periodic_breaks (breaks h₅ hR h)] with d hp τ g hg
    exact unique h hg ▸ hp
  exact Eventually.of_forall fun _ σ f hf => (h ⟨σ,f,hf⟩).elim

theorem count (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hR : Regular n R)
    (B : CircuitFamily n m k) :
    ∃ d : ℝ, 0 < d ∧ ∀ Q : Subdivision hn hR B.L, Q.t+Q.t < d →
      ∀ {ℓ T} (A : PhysicalSamples B Q ℓ T) {Y : Mesh Q} {Z η},
        Y.ShortPair Z η → η ≤ Q.radius →
        ∀ E w i, A.Passage Y E w i → ¬Y.Overfull Z (T E) w m := by
  have hu := eventually_all.mpr fun i => uniform_breaks h₅ hR (B.circuits i) B.L
  obtain ⟨d,hd,hh⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨d,hd,?_⟩
  intro Q hQ ℓ T A Y Z η hs hη E w i hp
  obtain ⟨he,t,ht,hp⟩ := hp
  exact (hh i _ _ (A.physical i)).not_overfull h₅ hs hη (A.physical i)
    hQ (A.ordered E he) (Ioo_subset_Icc_self ht)
    (fun l => subset_tsupport _ (hp l).2.2) (fun l => (hp l).2.1)

end Stage
end Polygon.Transfer.NormalForm.Sectors
