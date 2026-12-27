import Polygon.OrbitAbsentFamilySamples

/-! # Recovering discarded contributions in arbitrary order

The local comparison is needed only for retained words and words admitting
an interior passage on an actual physical orbit. For words in the latter
class discarded by a front or excess test, comparison with the already
proved error bound forces the full reference coefficient to vanish. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.PhysicalSamples
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n m k} {P : Subdivision hn hR B.L} {Y : Mesh P} {Z : Slab}
    {ℓ : ℝ} {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (T E)} {C D : Cutoff} {ι : Type}
    {x : space n} {U : ∀ c : Y.Center, c.Box}

omit [NeZero m] in
private theorem zero_coefficient {f : ℝ → ℂ}
    (hf : Rate ((m:ℝ)/2-3/4) (fun h s => h^((m:ℝ)/2-1) • f s)) :
    ∀ s ∈ Icc (0:ℝ) 1, f s = 0 := by
  intro s hs
  obtain ⟨A,hA⟩ := hf
  have ht : Tendsto (fun h : ℝ => A*h^((1:ℝ)/4)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => A*h^((1:ℝ)/4)) := by fun_prop (disch := norm_num)
    simpa [Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [hA,self_mem_nhdsWithin] with h ha (hh : 0 < h)
  have hx := ha s hs
  rw [norm_smul,Real.norm_of_nonneg (by positivity),
      show (m:ℝ)/2-3/4 = ((m:ℝ)/2-1)+(1/4) by ring, Real.rpow_add hh, mul_left_comm] at hx
  exact le_of_mul_le_mul_left hx (by positivity)

variable (A : PhysicalSamples B P ℓ T) (F : Mobile Y Z)
    (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Surrounds D (adjusted B hc))

def Relevant (Y : Mesh P) (Z : Slab) (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E)) : Prop :=
  w ∈ Mobile.kept (B:=B) (T:=T) Y Z m ℓ E ∨ ∃ i, A.Passage Y E w i

def CoreSymbols (x : space n) (U : ∀ c : Y.Center, c.Box) : Prop :=
  ∀ E, Isolated E → ∀ w : Y.SlotWord (T E), (∀ i, ¬ Y.nearTip ℓ (w i)) →
    A.Relevant Y Z E w →
      ∃ (q : ℕ) (V : Fin q → Y.Piece U x m),
        (∀ i, (V i).c.S = T E ∧ HEq (V i).c.w w) ∧
        Rate ((m:ℝ)/2-3/4) (fun h s => F.localTrace (B:=B) (T:=T) b hc hd x E w h s -
          ∑ i, (V i).mass h s) ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∑ i, (V i).value s =
          Mobile.amount B F A.ordered (A.origins Y) C x E w s

variable {A F b hc hd}

theorem CoreSymbols.missing (h : A.CoreSymbols F b hc hd x U) (h₅ : 5 ≤ n)
    (hu : ∀ c : Y.Center, c.Valid (U c) x)
    (hE : Isolated E) (hw : ∀ i, ¬ Y.nearTip ℓ (w i))
    (hk : w ∉ Mobile.kept (B:=B) (T:=T) Y Z m ℓ E) :
    ∀ s ∈ Icc (0:ℝ) 1, Mobile.amount B F A.ordered (A.origins Y) C x E w s = 0 := by
  by_cases hp : ∃ i, A.Passage Y E w i
  · have hh : Rate ((m:ℝ)/2-3/4) (F.localTrace (B:=B) (T:=T) b hc hd x E w) := by
      by_cases hmiss : Y.slotMiss Z (T E) w
      · exact F.slot_rapid b (adjusted_away B hc) hd.away x _ w hmiss
      have hs : w ∈ Y.surviving ℓ Z (T E) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hmiss⟩
      have ho : Y.Overfull Z (T E) w m := Classical.byContradiction fun h =>
        hk (Finset.mem_filter.mpr ⟨hs,h⟩)
      exact ho.rate h₅ F hs (adjusted_away B hc) hd x b
    obtain ⟨q,V,_,he,hv⟩ := h E hE w hw (.inr hp)
    have ht := Rate.sum Finset.univ _ (fun (i : Fin q) _ => (V i).estimate hu)
    obtain ⟨M,hM⟩ := (constant_rate (he.add (ht.lower (by linarith))) (-1)).add hh
    apply zero_coefficient (m:=m)
    refine ⟨M,?_⟩
    filter_upwards [hM] with t h₀ s hs
    simpa only [Finset.sum_sub_distrib,← Finset.smul_sum,hv s hs,sub_add_sub_cancel,
      neg_one_mul,neg_sub,sub_add_cancel] using h₀ s hs
  exact fun s _ => A.no_origin F (not_exists.mp hp) C x s

theorem CoreSymbols.symbols (h : A.CoreSymbols F b hc hd x U) (h₅ : 5 ≤ n)
    (hu : ∀ c : Y.Center, c.Valid (U c) x) :
    F.Symbols A.ordered (A.origins Y) b hc hd x U := by
  intro E hE w hw
  split
  next hk => exact h E hE w hw (.inl hk)
  next hk => exact h.missing h₅ hu hE hw hk

end Polygon.Transfer.NormalForm.Sectors.PhysicalSamples
