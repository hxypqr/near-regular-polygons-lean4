import Polygon.OrbitMobileTraceRapid
import Polygon.OrbitMobileTraceMerge

/-! # Erasing isolated corner visits before summing moving labels

Classifying visits on the coarse mesh keeps the schedule fixed as the
domain moves. The finer even gates are used inside every propagator. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h r : ℝ}
variable (F : Mobile Y Z)

open scoped Classical

/-- On the coarse mesh, adjacent corner visits are either impossible
or give arbitrarily rapid trace decay. -/
theorem spaced_rate (b : HilbertBasis ι ℂ Ambient) (H : Y.ClearMesh r)
    (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ) :
    Rate q (fun h s =>
      bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
      ∑ w ∈ Y.spacedWords r, F.value b C D x h s w) := by
  let V := Finset.univ.filter fun w => ¬ Y.Spaced r w
  have hv (w : Y.Word) (hw : w ∈ V) : Rate q (fun h s => F.value b C D x h s w) := by
    by_cases hm : Y.miss w
    · exact F.miss_rate b hc hd.away x q w hm
    refine ⟨0,?_⟩
    filter_upwards [F.value_sum b hc hd.away x] with h he s hs
    have hz : F.value b C D x h s w = 0 := by
      by_contra hne
      exact (Finset.mem_filter.mp hw).2 (retained_spaced H
        (Finset.mem_filter.mpr ⟨(he s hs).2.1 w hne,hm⟩))
    rw [hz,norm_zero,zero_mul]
  obtain ⟨M,hM⟩ := (F.full_rate b hc hd x q).add
    (Rate.sum V (fun w h s => F.value b C D x h s w) hv)
  refine ⟨M,?_⟩
  filter_upwards [hM] with h he s hs
  have hu := he s hs
  have hsum : (∑ w ∈ Y.spacedWords r, F.value b C D x h s w) +
      (∑ w ∈ V, F.value b C D x h s w) = ∑ w, F.value b C D x h s w :=
    Finset.sum_filter_add_sum_filter_not _ (Y.Spaced r) _
  rw [← hsum,← sub_sub,sub_add_cancel] at hu
  exact hu

/-- A cut carrying the identity when erased, and the sum of the
moving masks with fixed exterior labels otherwise. -/
def cutChain (z : space N) (r : ℝ) (E : Finset (Fin (P.n+1)))
    (h : ℝ) (hc : Away C) (hd : Away D) :=
  let K := body hn hR z
  let M := F.weighted z (Y.farMask r)
  chain (Window.link (Window.waveOp Y.W hd P.t K h) M)
    (Window.link (Window.waveOp Y.W hc P.t K h) M) P.n (erased E)

lemma pass_sum (hz : F.Ready z) (G : Tail.Fan.NormalData (body hn hR z) z)
    (hh : 0 < h) (hc : Away C) (r : ℝ) (E : Finset (Fin (P.n+1))) (i : Fin (P.n+1)) :
    ∑ j, Y.passMask r E i j • (F.G.layout z).window z Y.W C h P.t j =
      Window.link (Window.waveOp Y.W hc P.t (body hn hR z) h)
        (F.weighted z (Y.farMask r)) (erased E i) := by
  have H := hz.valid.family G hz.short hh
  simp_rw [hz.valid.window G hz.short.short hc hh P.t]
  by_cases hi : i ∈ E
  · simp only [Mesh.passMask,if_pos hi,one_smul,Window.link,erased,decide_eq_true hi,
      if_true,mul_one,Window.waveOp]
    exact (H.sum_identity _).symm
  simp only [Mesh.passMask,if_neg hi,Window.link,erased,decide_eq_false hi,
    Bool.false_eq_true,if_false,Window.waveOp,weighted,Finset.mul_sum,mul_smul_comm]
  rfl

theorem exterior_eq (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      (∑ w ∈ Y.spacedWords r, F.value b C D x h s w) =
      ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
        spatialTrace b (F.cutChain (h • s • x) r E h hc hd) := by
  filter_upwards [F.value_sum b hc hd x,along_arc x F.ready,
    along_arc x (normal_data hn hR),self_mem_nhdsWithin] with h ht hv ho hh s hs
  obtain ⟨M,hM⟩ := (ht s hs).2.2
  let z := h • s • x
  let T := fun B => (F.G.layout z).window z Y.W B h P.t
  have hl (E : Finset (Fin (P.n+1))) :
      spatialTrace b (F.cutChain z r E h hc hd) =
      ∑ w : Y.Word, (∏ i, Y.passMask r E i (w i)) * F.value b C D x h s w := by
    have he : layers (T D) (T C) P.n (Y.passMask r E) = F.cutChain z r E h hc hd :=
      layers_chain (erased E) _ (F.pass_sum (hv s hs) (ho s hs) hh hd r E)
        (F.pass_sum (hv s hs) (ho s hs) hh hc r E)
    rw [← he]
    exact layers_trace (T D) (T C) b P.n (Y.passMask r E) hM
  rw [Y.select_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp [z] at hl
  simp_rw [hl,Finset.mul_sum]
  rw [Finset.sum_comm (s:=S.powerset)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Y.select_expand,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_assoc ..

theorem schedule_exists (E : Finset (Fin (P.n+1))) (he : Isolated E) :
    ∃ S : Window.Schedule (P.n+1), Nonempty (Synced E S) ∧
      ∀ (r : ℝ) {C D : Cutoff} (hc : Away C) (hd : Away D) (x : space N),
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient),
      spatialTrace b (F.cutChain (h • s • x) r E h hc hd) =
        spatialTrace b (propagate (rawSteps Y.W hc hd P.t)
          (F.weighted (h • s • x) (Y.farMask r)) S.cuts (domain hn hR x h s) h) := by
  obtain ⟨S,hA,hS⟩ := synced_schedule he P.steps
  refine ⟨S,hA,?_⟩
  intro r C D hc hd x
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨_,_,hb⟩ := smooth_fourth Y.W hd hσ
  filter_upwards [hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h hs hh hu s hs' ι b
  let K := domain hn hR x h s
  let M := F.weighted (h • s • x) (Y.farMask r)
  refine hS (Window.waveOp Y.W hd P.t K h) (Window.waveOp Y.W hc P.t K h) M ?_ b
  intro i j
  have hm := hb _ (hs s hs') h P.t hh hu.le
  let g (i : Bool) : Operators Ambient := if i then 1 else M
  have ha := (double_square (smooth_diagonal K Y.W hd h P.t) hm (g i)).right (g j)
  unfold Window.link
  rw [← mul_assoc]
  exact ⟨_,ha⟩

theorem schedule_rate (H : Y.ClearMesh r) :
    ∃ T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
      (∀ E, Isolated E → Nonempty (Synced E (T E))) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          F.scheduled b r T hc hd.away x h s) := by
  let J := fun E : Finset (Fin (P.n+1)) => if Isolated E then E else ∅
  have hi (E) : Isolated (J E) := by
    unfold J
    split
    · assumption
    · simp [Isolated]
  choose T hT using fun E => F.schedule_exists (J E) (hi E)
  refine ⟨T,fun E he => ?_,?_⟩
  · have hf := (hT E).1
    rwa [show J E = E from if_pos he] at hf
  intro ι b C D hc hd x q
  obtain ⟨B,hB⟩ := F.spaced_rate b H hc hd x q
  refine ⟨B,?_⟩
  filter_upwards [hB,F.exterior_eq b r hc hd.away x,eventually_all.mpr (fun E =>
    (hT E).2 r hc hd.away x)] with h hb hg hf s hs
  have hu := hb s hs
  rw [hg s hs] at hu
  refine le_trans (le_of_eq (congrArg (fun c => ‖bandTrace (domain hn hR x h s) C h
    (Spectral.U (domain hn hR x h s) L) - c‖) ?_)) hu
  refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun E hE => ?_
  have ht := hf E s hs b
  rw [show J E = E from if_pos (CornerCutoff.erased_isolated hS hE)] at ht
  rw [ht]

end Polygon.Transfer.NormalForm.Sectors.Mobile
