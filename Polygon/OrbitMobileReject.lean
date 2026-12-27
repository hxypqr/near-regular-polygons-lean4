import Polygon.OrbitPacketBridgeRate

/-! # Removing excess visits from the moving trace

The number of cuts, their shields, and the surviving words are tested
on the coarse mesh. The operator estimate applies to the actual moving
gates. The selection is independent of both the scale and the arc parameter. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Classical
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {C D : Cutoff}
    {hc : Away C} {hd : Away D} {x : space n} {r : ℕ} {ι : Type}

namespace Mesh

/-- An order-r word has r+1 pairwise nonconsecutive shielded cuts with
the two folded terminal estimates required at the corresponding scale. -/
def Overfull (F : Mobile Y Z) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (hc : Away C) (hd : Away D) (x : space n) (r : ℕ) : Prop :=
  ∃ m : ℕ, r = m+3 ∧
    ∃ (A : Finset (Fin (S.degree+1))) (ha : A.card = m+4),
      (∀ j ∈ A, Y.Shielded Z S w j) ∧ (∀ j ∈ A, j+1 ∉ A) ∧
      Confined Y.A P.radius (P.t+P.t) Z ∧
      ∃ b a : ℝ, 0 < b ∧ b ≤ a ∧ InBandPass C D b a ∧
        FoldedTests F S w ha hc hd x b a (target (m+3)+1+2)

theorem Overfull.rate {F : Mobile Y Z} (h₅ : 5 ≤ n) (hw : w ∈ Y.surviving ℓ Z S)
    (hof : Overfull F S w hc hd x r) (b : HilbertBasis ι ℂ Ambient) :
    Rate ((r:ℝ)/2-3/4) (fun h s => spatialTrace b (F.product (h • s • x) hc hd h S w)) := by
  obtain ⟨m,rfl,A,ha,hs,hnn,hz,u,v,hu,hv,ht,he⟩ := hof
  exact mobile_slot_rate h₅ F hw ha hs hnn hz hc hd hu hv ht x he b

end Mesh

namespace Mobile
variable (F : Mobile Y Z)

/-- Signed sum over the surviving coarse words for which the excess-cut
estimate has not already disposed of the moving product. -/
def trimmed (b : HilbertBasis ι ℂ Ambient) (ℓ : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space n) (r : ℕ) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w ∈ (Y.surviving ℓ Z (T E)).filter (fun w => ¬ Mesh.Overfull F (T E) w hc hd x r),
      spatialTrace b (F.product (h • s • x) hc hd h (T E) w)

theorem trimmed_error (h₅ : 5 ≤ n) (b : HilbertBasis ι ℂ Ambient) (ℓ : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space n) (r : ℕ) :
    Rate ((r:ℝ)/2-3/4) (fun h s =>
      F.pruned b ℓ T hc hd x h s - F.trimmed b ℓ T hc hd x r h s) := by
  let f E (w : Y.SlotWord (T E)) (h s : ℝ) :=
    spatialTrace b (F.product (h • s • x) hc hd h (T E) w)
  let p E (w : Y.SlotWord (T E)) := Mesh.Overfull F (T E) w hc hd x r
  refine signed_rate (fun E h s => ∑ w ∈ Y.surviving ℓ Z (T E), f E w h s)
    (fun E h s => ∑ w ∈ (Y.surviving ℓ Z (T E)).filter (fun w => ¬ p E w), f E w h s)
    (fun E => ?_)
  have he (h s : ℝ) :
      (∑ w ∈ Y.surviving ℓ Z (T E), f E w h s) -
        (∑ w ∈ (Y.surviving ℓ Z (T E)).filter (fun w => ¬ p E w), f E w h s) =
      ∑ w ∈ (Y.surviving ℓ Z (T E)).filter (p E), f E w h s :=
    sub_eq_iff_eq_add.mpr (Finset.sum_filter_add_sum_filter_not _ (p E) _).symm
  simp_rw [he]
  refine Rate.sum _ (f E) fun w hw => ?_
  obtain ⟨hw,hp⟩ := Finset.mem_filter.mp hw
  exact Mesh.Overfull.rate h₅ hw hp b

/-- The same schedule works for all directions, bands and ambient bases.
The discarded terms cost at most the desired remainder for the circuit order. -/
theorem observed_trimmed {r j : ℕ} [NeZero r] (B : CircuitFamily n r j)
    {P : Subdivision hn hR B.L} {Y : Mesh P} (F : Mobile Y Z)
    (h₅ : 5 ≤ n) (H : Y.ClearMesh ℓ) :
    ∃ T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      (∀ E, Isolated E → Nonempty (Synced E (T E))) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D (adjusted B hc)) (x : space n),
        Rate ((r:ℝ)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
          F.trimmed b ℓ T (adjusted_away B hc) hd.away x r h s) := by
  obtain ⟨T,hs,hT⟩ := F.observed_pruned B H
  refine ⟨T,hs,?_⟩
  intro ι b C D hc hd x
  simpa only [sub_add_sub_cancel] using (hT b hc hd x ((r:ℝ)/2-3/4)).add
    (F.trimmed_error h₅ b ℓ T (adjusted_away B hc) hd.away x r)

end Mobile
end Polygon.Transfer.NormalForm.Sectors
