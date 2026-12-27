import Polygon.OrbitHexWindowExactSync

/-! # The observed operator trace with the exact registration of every gate -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

variable {n : ℕ} {C D : Cutoff}

theorem synced_schedule {E : Finset (Fin (n+1))} (h : Isolated E) (hn : 4 ≤ n) :
    ∃ A : Window.Schedule (n+1), Nonempty (Synced E A) ∧ ∀ D C M : Operators Ambient,
      (∀ i j, ∃ B, Square (Window.link D M i * Window.link D M j) B) →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient),
      spatialTrace b (chain (Window.link D M) (Window.link C M) n (erased E)) =
        spatialTrace b (interpret D C M A.cuts) := by
  let w := erased E
  have h' := cuts_valid h
  cases he : w (Fin.last n) with
  | false =>
    have hf : Window.finish w = 1 := by simp [Window.finish,he]
    have hv : legalCuts .empty w := ⟨fun _ => rfl,h'.2⟩
    obtain ⟨l,⟨h₁,h₂,h₃⟩,ht⟩ := registered hv (by simp [Hold.tests,hf])
    refine ⟨⟨l,by simpa [Hold.width,hf] using h₁,
      by simpa [Hold.tests,hf] using h₂⟩,registers_sync ht ?_,?_⟩
    · have hh : Fin.last n ∉ E := by simpa [w,erased] using he
      simp [Hold.width,hh]
    intro D C M _ ι b
    change spatialTrace b (chain (Window.link D M) (Window.link C M) n w) = spatialTrace b (interpret D C M l)
    rw [chain_end,h₃]
    simp [Window.link,he,Hold.apply]
  | true =>
    have hf : Window.finish w = 0 := by simp [Window.finish,he]
    have hv : legalCuts .final w := ⟨fun h₀ => (h'.1 h₀ he).elim,h'.2⟩
    obtain ⟨l,⟨h₁,h₂,h₃⟩,ht⟩ := registered hv (by simp [Hold.tests,hf])
    refine ⟨⟨l,by simpa [Hold.width,hf,Nat.add_comm] using h₁,
      by simpa [Hold.tests,hf] using h₂⟩,registers_sync ht ?_,?_⟩
    · have hh : Fin.last n ∈ E := by simpa [w,erased] using he
      simp [Hold.width,hh]
    intro D C M hsq ι b
    change spatialTrace b (chain (Window.link D M) (Window.link C M) n w) = spatialTrace b (interpret D C M l)
    rw [chain_end,initial_rotate hn hsq,h₃]
    simp [Window.link,he,Hold.apply]


namespace Mesh
variable (Y : Mesh P)

theorem synced_exists (E : Finset (Fin (P.n+1))) (he : Isolated E) :
    ∃ S : Window.Schedule (P.n+1), Nonempty (Synced E S) ∧ ∀ (r : ℝ) {C D : Cutoff} (hc : Away C) (hd : Away D)
      (x : space 6), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient),
        spatialTrace b (Y.cutChain r E (domain hn hR x h s) h hc hd) =
          spatialTrace b (Y.scheduled r S (domain hn hR x h s) h hc hd) := by
  obtain ⟨S,hA,hS⟩ := synced_schedule he P.steps
  refine ⟨S,hA,?_⟩
  intro r C D hc hd x
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨_,_,hb⟩ := smooth_fourth Y.W hd hσ
  filter_upwards [hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h hs hh hu s hs' ι b
  rw [Y.encoded_chain]
  unfold scheduled
  apply hS
  intro i j
  let K := domain hn hR x h s
  have hm := hb _ (hs s hs') h P.t hh hu.le
  let g (i : Bool) : Operators Ambient := if i then 1 else Y.exteriorMult r
  have ha := (double_square (smooth_diagonal K Y.W hd h P.t) hm (g i)).right (g j)
  unfold Window.link
  rw [← mul_assoc]
  exact ⟨_,ha⟩


theorem synced_rate {r : ℝ} (H : Y.ClearMesh r) :
    ∃ F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      (∀ E, Isolated E → Nonempty (Synced E (F E))) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D C) (x : space 6) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          Y.scheduleTrace b r F hc hd.away x h s) := by
  classical
  let J := fun E : Finset (Fin (P.n+1)) => if Isolated E then E else ∅
  have hi (E) : Isolated (J E) := by
    unfold J
    split
    · assumption
    · simp [Isolated]
  choose F hF using fun E => Y.synced_exists (J E) (hi E)
  refine ⟨F,fun E he => ?_,?_⟩
  · have hf := (hF E).1
    rwa [show J E = E from if_pos he] at hf
  intro ι b C D hc hd x q
  obtain ⟨B,hB⟩ := Y.exterior_rate b H hc hd x q
  refine ⟨B,?_⟩
  filter_upwards [hB,eventually_all.mpr (fun E => (hF E).2 r hc hd.away x)]
    with h hb hf s hs
  have he : Y.exteriorTrace b r hc hd.away x h s = Y.scheduleTrace b r F hc hd.away x h s := by
    refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun E hE => ?_
    have ht := hf E s hs b
    rw [show J E = E from if_pos (CornerCutoff.erased_isolated hS hE)] at ht
    rw [ht]
  rw [← he]
  exact hb s hs


end Mesh
end Polygon.Transfer.NormalForm.Sectors

