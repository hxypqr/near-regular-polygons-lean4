import Polygon.OrbitSpatialExactTrace

/-! # Comparing the finite symbols with the explicit circuit densities

The oscillatory estimate in this criterion contains neither retarded
tip responses nor auxiliary test amplitudes. It still requires the
normal stationary phase computation and the count of basepoints. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}

variable {m j : ℕ} {M : CircuitFamily N (m+1) j} {U : Y.Anchors}
    {r η : ℝ} {σ : Accuracy P} {hc : Away C}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

def TruncatedComparison (Y : Mesh P) (M : CircuitFamily N (m+1) j) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (Z : Slab)
    (σ : Accuracy P) (η : ℝ) (U : Y.Anchors) (hc : Away C) (D : Cutoff) (x : space N) :=
  ∃ k : ℕ, target (m+1) ≤ k ∧ Rate (target (m+1)) (fun h s =>
    Y.truncatedTrace (m+1) r F Z σ η U (adjusted M hc) D x k h s -
      ∑ i, contribution C M.L (M.circuits i) h (s • x))

theorem TruncatedComparison.rate (h₅ : 5 ≤ N)
    (hv : ShieldedTerms Y r Z σ η U M) (H : Surrounds D (adjusted M hc))
    (ht : Y.TruncatedComparison M r F Z σ η U hc D x) :
    Rate (target (m+1)) (fun h s => Y.leadingTrace (m+1) r F Z σ η U (adjusted M hc) D x h s -
      h^(((m:ℝ)+1)/2-1) • M.geometric C h (s • x)) := by
  obtain ⟨k,hk,he⟩ := ht
  obtain ⟨A,hA⟩ := (trace_truncation h₅ hv H F x hk).add he
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha (hh : 0 < h) s hs
  simpa only [sum_contribution M C _ hh,sub_add_sub_cancel,Nat.cast_succ] using ha s hs

theorem TruncatedComparison.of_midpoint (h₅ : 5 ≤ N)
    (hi : ∀ i, inward (M.circuits i)) (hv : ShieldedTerms Y r Z σ η U M)
    (H : Surrounds D (adjusted M hc))
    (ht : Y.MidpointComparison M r F Z σ η U hc D x) :
    Y.TruncatedComparison M r F Z σ η U hc D x := by
  obtain ⟨k,hk⟩ := exists_nat_gt (target (m+1))
  obtain ⟨A,hA⟩ := trace_truncation h₅ hv H F x hk.le
  obtain ⟨B,hB⟩ := ht.rate h₅ hi
  refine ⟨k,hk.le,A+B,?_⟩
  filter_upwards [hA,hB,self_mem_nhdsWithin] with h ha hb (hh : 0 < h) s hs
  rw [sum_contribution M C _ hh,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Y.leadingTrace (m+1) r F Z σ η U (adjusted M hc) D x h s) _).trans ?_
  rw [norm_sub_rev]
  exact add_le_add (ha s hs) (hb s hs)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
