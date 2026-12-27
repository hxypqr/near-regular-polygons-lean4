import Polygon.OrbitAbsentCount

/-! # Discarded words have zero reference mass

Only words supported away from the corners need to be compared. Keep
all actual interior passages, even in a word separately certified to have
a rapidly decreasing trace. In that case uniqueness of the leading
coefficient disposes of its entire reference contribution. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.HexSamples
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical
variable {R : Body} {ℓ : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P} {Z : Slab}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (T E)} {C D : Cutoff} {ι : Type}
    {x : space 6} {U : ∀ c : Y.Center, c.Box}

private theorem zero_coefficient {f : ℝ → ℂ}
    (hf : Rate ((3:ℝ)/2-3/4) (fun h s => h^((3:ℝ)/2-1) • f s)) :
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
      show (3:ℝ)/2-3/4 = (3/2-1)+(1/4) by norm_num, Real.rpow_add hh, mul_left_comm] at hx
  exact le_of_mul_le_mul_left hx (by positivity)

variable (A : HexSamples P ℓ T) (hP : P.t < 1) (F : Mobile Y Z)
    (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Surrounds D (adjusted (Hexagon.Physical.family (trials_pos j)) hc))

/-- Only words below the excess threshold, and either not certified
off-front or actually reached by one of the reference orbits. -/
def Relevant (Y : Mesh P) (Z : Slab) (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E)) : Prop :=
  ¬ Y.Overfull Z (T E) w 3 ∧ (¬ Y.slotMiss Z (T E) w ∨ ∃ i, A.Passage Y E w i)

def CoreSymbols (x : space 6) (U : ∀ c : Y.Center, c.Box) : Prop :=
  ∀ E, Isolated E → ∀ w : Y.SlotWord (T E), (∀ i, ¬ Y.nearTip ℓ (w i)) →
    A.Relevant Y Z E w →
      ∃ (q : ℕ) (V : Fin q → Y.Piece U x 3),
        (∀ i, (V i).c.S = T E ∧ HEq (V i).c.w w) ∧
        Rate ((3:ℝ)/2-3/4) (fun h s => F.localTrace (B:=(Hexagon.Physical.family (trials_pos j))) (T:=T) b hc hd x E w h s -
          ∑ i, (V i).mass h s) ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∑ i, (V i).value s =
          Mobile.amount (Hexagon.Physical.family (trials_pos j)) F A.ordered (A.origins Y hP) C x E w s

variable {A hP F b hc hd}

theorem CoreSymbols.missing (h : A.CoreSymbols hP F b hc hd x U) (ha : A.FineClock)
    (hu : ∀ c : Y.Center, c.Valid (U c) x)
    (hE : Isolated E) (hw : ∀ i, ¬ Y.nearTip ℓ (w i))
    (hk : w ∉ Mobile.kept (B:=(Hexagon.Physical.family (trials_pos j))) (T:=T) Y Z 3 ℓ E) :
    ∀ s ∈ Icc (0:ℝ) 1, Mobile.amount (Hexagon.Physical.family (trials_pos j)) F A.ordered (A.origins Y hP) C x E w s = 0 := by
  by_cases hp : ∃ i, A.Passage Y E w i
  · have ho := ha.not_overfull (Z:=Z) hp.choose_spec
    have hm : Y.slotMiss Z (T E) w := by
      by_contra hne
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hne⟩,ho⟩)
    obtain ⟨q,V,_,he,hv⟩ := h E hE w hw ⟨ho,.inr hp⟩
    have hh := F.slot_rapid b (adjusted_away (Hexagon.Physical.family (trials_pos j)) hc) hd.away x ((3:ℝ)/2-3/4) w hm
    have ht := Rate.sum Finset.univ _ (fun (i : Fin q) _ => (V i).estimate hu)
    obtain ⟨M,hM⟩ := (constant_rate (he.add (ht.lower (by norm_num))) (-1)).add hh
    apply zero_coefficient
    refine ⟨M,?_⟩
    filter_upwards [hM] with t h₀ s hs
    have h₁ := h₀ s hs
    simp only [Finset.sum_sub_distrib,← Finset.smul_sum,hv s hs,sub_add_sub_cancel,
      neg_one_mul,neg_sub,Mobile.localTrace] at h₁
    erw [sub_add_cancel] at h₁
    simpa only [Nat.cast_ofNat] using h₁
  exact fun s _ => A.no_origin hP F (not_exists.mp hp) C x s

theorem CoreSymbols.symbols (h : A.CoreSymbols hP F b hc hd x U) (ha : A.FineClock)
    (hu : ∀ c : Y.Center, c.Valid (U c) x) :
    F.Symbols A.ordered (A.origins Y hP) b hc hd x U := by
  intro E hE w hw
  split
  next hk =>
    obtain ⟨hs,ho⟩ := Finset.mem_filter.mp hk
    exact h E hE w hw ⟨ho,.inl (Finset.mem_filter.mp hs).2.2⟩
  next hk => exact h.missing ha hu hE hw hk

end Polygon.Transfer.NormalForm.Sectors.HexSamples
