import Polygon.OrbitMobileTraceBand

/-! # Replacing the exact spectral observation by short time windows

The only approximation here is the time cutoff. Even partitions can
depend on the deformation, with no dependence of the constants on
that choice. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h r : ℝ}
variable (F : Mobile Y Z)

/-- A word of the single-step time subdivision. -/
def value (b : HilbertBasis ι ℂ Ambient) (C D : Cutoff)
    (x : space N) (h s : ℝ) (w : Y.Word) :=
  spatialTrace b ((F.G.layout (h • s • x)).product C D (h • s • x) Y.W h P.t P.n w)

private lemma links_mono {α : Type} {p q : α → α → Prop} (h : ∀ i j, p i j → q i j)
    (k : ℕ) (w : Fin (k+1) → α) (hw : links p p k w) : links q q k w := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => exact h _ _ hw
    | succ k =>
      rw [links] at hw ⊢
      exact ⟨h _ _ hw.1,ih (Fin.tail w) hw.2⟩

theorem paths_mono (hz : F.Ready z) :
    paths (F.G.layout z).m P.t P.n ⊆ paths Y.A.m P.t P.n := by
  intro w hw
  have hh (i j : Fin Y.A.count) :
      Reach (F.G.m z i) (F.G.m z j) |P.t| → Reach (Y.A.m i) (Y.A.m j) |P.t| := by
    rintro ⟨x,hx,y,hy,hd⟩
    exact ⟨x,hz.support i hx,y,hz.support j hy,hd⟩
  obtain ⟨hl,he⟩ := (Finset.mem_filter.mp hw).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,links_mono hh _ w hl,hh _ _ he⟩

/-- The full sum of time-window products equals the smoothed spectral
trace exactly. Every nonzero term has a coarse reachable word. -/
theorem value_sum (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Away D)
    (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      let K := domain hn hR x h s
      (∑ w : Y.Word, F.value b C D x h s w) =
        Strict.trace (basis K) (Window.smooth K Y.W hd h P.t ^ P.n *
          Window.smooth K Y.W hc h P.t) ∧
      (∀ w, F.value b C D x h s w ≠ 0 → w ∈ paths Y.A.m P.t P.n) ∧
      ∃ M, ∀ w, TraceBound ((F.G.layout (h • s • x)).product C D (h • s • x)
        Y.W h P.t P.n w) M := by
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨_,_,hb⟩ := smooth_fourth Y.W hd hσ
  filter_upwards [along_arc x F.ready,along_arc x (normal_data hn hR),
    hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h hv ho hs hh hu s hs'
  change 0 < h at hh
  have hz := hv s hs'
  have hA := hz.valid.family (ho s hs') hz.short hh
  obtain ⟨δ,hδ,hreach⟩ := hz.short.reaches
  have hD := hb _ (hs s hs') h P.t hh hu.le
  have live (w : Y.Word) (hw : F.value b C D x h s w ≠ 0) :
      w ∈ paths (F.G.layout (h • s • x)).m P.t P.n :=
    hA.slab_live hreach hδ hc hd P.steps hD b hw
  refine ⟨?_,fun w hw => F.paths_mono hz (live w hw),_,hA.slab_bound hc hd P.steps hD⟩
  refine Eq.trans ?_ (hA.slab_trace hreach hδ hc hd P.steps hD b)
  exact (Finset.sum_subset (Finset.subset_univ _)
    (fun w _ hw => not_ne_iff.mp fun hu => hw (live w hu))).symm

theorem full_rate (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Surrounds D C)
    (x : space N) (q : ℝ) :
    Rate q (fun h s =>
      bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
        ∑ w : Y.Word, F.value b C D x h s w) := by
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨M,hM⟩ := (slab_rapid hn hR hc hd Y.confined.captures x L P.steps P.duration j).lower hj.le
  refine ⟨M,?_⟩
  filter_upwards [F.value_sum b hc hd.away x,hM] with h he hm s hs
  rw [(he s hs).1]
  exact hm s hs

/-- For each coarse word the moving trace is exactly the integral with
the moving masks. -/
theorem value_integral (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Away D)
    (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∃ hz : F.Ready (h • s • x), ∀ w : Y.Word, F.value b C D x h s w =
        (F.place (h • s • x) hz).integral C D x h s w := by
  filter_upwards [along_arc x F.ready,along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h hv ho hh s hs
  have hz := hv s hs
  refine ⟨hz,fun w => ?_⟩
  have he := hz.valid.kernels hz.fine.smooth (ho s hs) hz.short hd hh
  have he' := hz.valid.kernels hz.fine.smooth (ho s hs) hz.short hc hh
  exact he.trace he' b (show 1 ≤ P.n by linarith [P.steps]) w

/-- Clearance is needed only on the original mesh. A retained word has
a point in every support by reachability, so two consecutive near gates
would contradict that clearance. -/
theorem retained_spaced (H : Y.ClearMesh r) {w : Y.Word} (hw : w ∈ Y.retained) :
    Y.Spaced r w := by
  have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have hx (i) : ∃ x, x ∈ Y.A.supports (w i) := by
    obtain ⟨x,hx,_⟩ := cyclic_step hv i
    exact ⟨x,hx⟩
  choose X hX using hx
  intro i hi hp
  exact (H w hw X hX i).elim (hp _ (hX _)) (hi _ (hX _))

end Polygon.Transfer.NormalForm.Sectors.Mobile
