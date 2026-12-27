import Polygon.OrbitAbsentClock
import Polygon.OrbitAbsentCycle

/-! # Charge shielded cuts to distinct vertex visits of the reference orbit -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate Shear Shear.Billiard Ray
open scoped Classical
variable {R : Body} {L ℓ : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
namespace HexCurve
variable {p q x y v : Plane} {e j : Fin 6} {f g : ℝ → Plane} {a b d t : ℝ}

variable {E : Finset (Fin (P.n+1))} {D : Circuit 6 3}

private lemma unique_time {a b c d s u L : ℝ}
    (ha : u ≤ a) (hb : b ≤ u+L) (_hc : u ≤ c) (hd : d ≤ u+L)
    (h : b ≤ c)
    (h₁ : s ∈ Ico a b ∨ s+L ∈ Ico a b)
    (h₂ : s ∈ Ico c d ∨ s+L ∈ Ico c d) : False := by
  rcases h₁ with ⟨h₁,h₁'⟩|⟨h₁,h₁'⟩ <;> rcases h₂ with ⟨h₂,h₂'⟩|⟨h₂,h₂'⟩ <;> linarith

theorem ThreeBreaks.not_overfull (H : ThreeBreaks f L d) (hf : Follows R D L f)
    (hP : P.t+P.t < d) (A : Synced E S) (ht : t ∈ Icc 0 L)
    (hx : ∀ i, A.read (sample P f t) i ∈ Y.A.supports (w i))
    (hy : ∀ i, A.read (sample P f t) i ∈ interior R.pts) :
    ¬Y.Overfull Z S w 3 := by
  rintro ⟨m,hm,B,hB,hs,_,hz⟩
  obtain ⟨u,hu,he⟩ := unwrap A (hf.chain.finish.trans hf.chain.start.symm) ht
  obtain ⟨Q,_,hq⟩ := H
  let a i := finish P S u i - elapsed P S i
  let b i := finish P S u i
  have ha (i) : u ≤ a i := start_ge u i
  have hb (i) : b i ≤ u+L := finish_le u i
  have hbad (i) (hi : i ∈ B) : ∃ j, Q j ∈ Ico (a i) (b i) ∨ Q j+L ∈ Ico (a i) (b i) := by
    have h₀ : b i-a i = elapsed P S i := sub_sub_cancel _ _
    have h₁ : 0 < elapsed P S i := elapsed_pos S i
    have h₂ : elapsed P S i < d := by
      unfold elapsed TimeSlot.instant
      split <;> linarith [P.pos]
    refine hq _ _ (hu.1.trans (ha i)) (by linarith) (by linarith [hb i,hu.2])
      (h₀.trans_lt h₂) ?_
    rw [h₀,show glue f f L (a i) = _ from (he i).2.symm,
      show glue f f L (b i) = _ from (he i).1.symm]
    exact fun h => h.not_shielded hz (hx _) (hy _) (hx _) (hy _) (hs i hi)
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
  rw [Fintype.card_coe,Fintype.card_fin] at hc
  omega

end HexCurve

namespace HexSamples
variable {j : Fin 12} {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)} {E : Finset (Fin (P.n+1))}
    {w : Y.SlotWord (T E)} {i : Fin 48}

/-- The small-flight condition is verified simultaneously for all 48
physical orbits before any particular mesh or clearing radius is selected. -/
def FineClock (A : HexSamples P ℓ T) : Prop :=
  ∃ d, P.t+P.t < d ∧ ∀ i, HexCurve.ThreeBreaks (A.route i) (baseLength (trials j)) d

theorem fine_clock (hR : Regular 6 R) (j : Fin 12) :
    ∃ d : ℝ, 0 < d ∧
      ∀ {P : Subdivision hn hR (baseLength (trials j))}, P.t+P.t < d →
      ∀ {ℓ : ℝ} {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
        (A : HexSamples P ℓ T), A.FineClock := by
  obtain ⟨d,hd,he⟩ := HexCurve.family_radius hR j
  exact ⟨d,hd,fun {_} hP {_ _} A => ⟨d,hP,fun i => he i _ (A.physical i)⟩⟩

variable {A : HexSamples P ℓ T}
theorem FineClock.not_overfull (hA : A.FineClock) (hp : A.Passage Y E w i) :
    ¬ Y.Overfull Z (T E) w 3 := by
  obtain ⟨d,hd,he⟩ := hA
  obtain ⟨h,t,ht,hp⟩ := hp
  exact (he i).not_overfull (A.physical i) hd (A.ordered E h) (Ioo_subset_Icc_self ht)
    (fun l => subset_tsupport _ (hp l).2.2) (fun l => (hp l).2.1)

theorem FineClock.amount_zero (hA : A.FineClock) (hP : P.t < 1)
    (F : Mobile Y Z) (ho : Y.Overfull Z (T E) w 3)
    (C : Cutoff) (x : space 6) (s : ℝ) :
    Mobile.amount (Hexagon.Physical.family (trials_pos j)) F A.ordered
      (A.origins Y hP) C x E w s = 0 :=
  A.no_origin hP F (fun _ h => hA.not_overfull h ho) C x s

end HexSamples
end Polygon.Transfer.NormalForm.Sectors
