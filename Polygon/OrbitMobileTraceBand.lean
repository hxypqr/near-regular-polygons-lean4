import Polygon.OrbitMobileTrace

/-! # Exact decomposition of the spectral trace with moving even gates

All bands are inserted before expanding the partition, so no commutator
estimate is needed. The sum is indexed by the original spatial mesh. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h r : ℝ}
variable (F : Mobile Y Z)

open scoped InnerProductSpace
open Hexagon.Packet.Spectral.Charts

private lemma band_square (K : Body) (D : Cutoff) (hh : 0 < h) (t : ℝ) :
    ∃ M, Square (padded K (nested K D h t)) M := by
  obtain ⟨n,hn⟩ := band_finite K D hh
  have hs : Summable (fun i => ‖nested K D h t (basis K i)‖^2) := by
    apply summable_of_ne_finset_zero (s:=Finset.range n)
    intro i hi
    change ‖Spectral.U K t (band K D h (basis K i))‖^2 = 0
    simp [hn i (le_of_not_gt (mt Finset.mem_range.mpr hi))]
  exact ⟨_,lift_square ⟨hs,le_rfl⟩⟩

private lemma sum_of_square {α : Type} [Fintype α] (T V : α → Operators Ambient)
    (b : HilbertBasis ι ℂ Ambient) {n : ℕ} (hn : 2 ≤ n)
    (ht : ∀ i, ∃ M, Square (T i) M) :
    spatialTrace b ((∑ i, T i)^n * (∑ i, V i)) = ∑ w, spatialTrace b (chain T V n w) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← chain_sum]
  unfold spatialTrace
  simp_rw [_root_.sum_apply,inner_sum]
  apply Summable.tsum_finsetSum
  intro w _
  obtain ⟨_,hu⟩ := ht (w 0)
  obtain ⟨_,hv⟩ := ht (Fin.tail w 0)
  rw [chain,chain]
  exact (hu.product (hv.right _) b).1.of_norm

private lemma padded_band_trace (K : Body) (b : HilbertBasis ι ℂ Ambient)
    (C : Cutoff) (hh : 0 < h) (t : ℝ) :
    spatialTrace b (padded K (nested K C h t)) = bandTrace K C h (Spectral.U K t) := by
  obtain ⟨n,hn⟩ := band_finite K C hh
  have hs : Summable (fun i => ‖bandCoeff K C h i * Spectral.frequency K t i‖) := by
    apply summable_of_ne_finset_zero (s:=Finset.range n)
    intro i hi
    have he := hn i (le_of_not_gt (mt Finset.mem_range.mpr hi))
    rw [band_basis,smul_eq_zero] at he
    simp [he.resolve_right ((basis K).orthonormal.ne_zero i)]
  rw [bandTrace,Window.trace_eq (band_basis K C h) (U_basis K t)]
  refine (spatial_sum b ?_ hs).tsum_eq
  intro i
  change Spectral.U K t (band K C h (basis K i)) = _
  rw [band_basis,map_smul,U_basis,smul_smul]

private lemma nested_steps (K : Body) (hd : Surrounds D C)
    (h t : ℝ) (n : ℕ) (ht : (n:ℝ)*t + t = L) :
    nested K D h t ^ n * nested K C h t = nested K C h L := by
  rw [← repeat_roll]
  conv_lhs => rhs; rw [nested]
  rw [← band_commute K C h t,← mul_assoc,hd.resolve,mul_assoc (Spectral.U K (time _)),
    band_commute K C h t,← mul_assoc (Spectral.U K (time _)),group,repeat_time,ht]
  rfl

/-- A band-limited physical step followed on the input side by a moving gate. -/
def bandStep (z : space N) (C : Cutoff) (h : ℝ) (i : Fin Y.A.count) :=
  padded (body hn hR z) (nested (body hn hR z) C h P.t) * (F.G.m z i).multiplier

def bandProduct (z : space N) (C D : Cutoff) (h : ℝ) (w : Y.Word) :=
  chain (F.bandStep z D h) (F.bandStep z C h) P.n w

/-- Exact at every admissible deformation and every positive frequency scale.
The left side is independent of the chosen spatial basis. -/
theorem band_trace (b : HilbertBasis ι ℂ Ambient) (hz : F.Ready z)
    (hd : Surrounds D C) (hh : 0 < h) :
    bandTrace (body hn hR z) C h (Spectral.U (body hn hR z) L) =
      ∑ w : Y.Word, spatialTrace b (F.bandProduct z C D h w) := by
  let K := body hn hR z
  have hs (C : Cutoff) :
      (∑ i, F.bandStep z C h i) = padded K (nested K C h P.t) :=
    (Charts.padded_resolve (F.G.m z) hz.valid.2.1 _).symm
  have hq (i) : ∃ M, Square (F.bandStep z D h i) M := by
    obtain ⟨M,hM⟩ := band_square K D hh P.t
    exact ⟨_,hM.right _⟩
  have he := sum_of_square (F.bandStep z D h) (F.bandStep z C h) b
    (show 2 ≤ P.n by linarith [P.steps]) hq
  rw [hs,hs,padded_iterate,nested_steps K hd _ _ _ P.duration,padded_band_trace K b C hh] at he
  exact he

/-- The actual unscaled spectral observation along a deformation arc. -/
theorem observed_trace {m j : ℕ} [NeZero m] (B : CircuitFamily N m j)
    {P : Subdivision hn hR B.L} {Y : Mesh P} (F : Mobile Y Z)
    (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Surrounds D (adjusted B hc))
    (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      B.unscaled C hn hR h (s • x) = ∑ w : Y.Word,
        spatialTrace b (F.bandProduct (h • s • x) (adjusted B hc) D h w) := by
  filter_upwards [along_arc x F.ready,self_mem_nhdsWithin] with h hv hh s hs
  rw [observed B hn hR hc]
  exact F.band_trace b (hv s hs) hd hh

end Polygon.Transfer.NormalForm.Sectors.Mobile
