import Polygon.OrbitMobileCover
import Polygon.OrbitMobileReject
import Polygon.OrbitMobileOrigin

/-! # From individual localized smooth symbols to the measured trace

The sign, multiplicity, total period, moving phase error, and the discarded
words are all accounted for here. No integrated wave estimate is requested
from the cover of a critical word. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Classical
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n r k} {P : Subdivision hn hR B.L} {Y : Mesh P}
    {Z : Slab} {C D : Cutoff} {ι : Type} {ℓ : ℝ} {x : space n}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

namespace Mobile
variable (F : Mobile Y Z) (H : ∀ E, Isolated E → Synced E (T E))
    (A : Origins B Y ℓ) (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (hd : Surrounds D (adjusted B hc))

def kept (ℓ : ℝ) (x : space n) (E : Finset (Fin (P.n+1))) :=
  (Y.surviving ℓ Z (T E)).filter (fun w =>
    ¬ Mesh.Overfull F (T E) w (adjusted_away B hc) hd.away x r)

def localTrace (x : space n) (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E)) (h s : ℝ) :=
  spatialTrace b (F.product (h • s • x) (adjusted_away B hc) hd.away h (T E) w)

/-- The first comparison is with *oscillatory integrals*, before stationary
phase. The second is a formula on their reference axes only. -/
def Symbols (x : space n) (U : ∀ c : Y.Center, c.Box) : Prop :=
  ∀ E, Isolated E → ∀ w : Y.SlotWord (T E), (∀ i, ¬ Y.nearTip ℓ (w i)) →
    if w ∈ F.kept (T:=T) hc hd ℓ x E then
      ∃ (q : ℕ) (V : Fin q → Y.Piece U x r),
        (∀ i, (V i).c.S = T E ∧ HEq (V i).c.w w) ∧
        Rate ((r:ℝ)/2-3/4) (fun h s => F.localTrace (T:=T) b hc hd x E w h s -
          ∑ i, (V i).mass h s) ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∑ i, (V i).value s = amount B F H A C x E w s
    else ∀ s ∈ Icc (0:ℝ) 1, amount B F H A C x E w s = 0

variable {U : ∀ c : Y.Center, c.Box}

theorem symbol_rate (hv : F.Symbols H A b hc hd x U)
    (hu : ∀ c : Y.Center, c.Valid (U c) x)
    (E) (hE : Isolated E) (w : Y.SlotWord (T E)) :
    Rate ((r:ℝ)/2-3/4) (fun h s =>
      (if w ∈ F.kept (T:=T) hc hd ℓ x E then F.localTrace (T:=T) b hc hd x E w h s else 0) -
      h^((r:ℝ)/2-1) • amount B F H A C x E w s) := by
  by_cases hw : ∀ i, ¬ Y.nearTip ℓ (w i)
  · have h := hv E hE w hw
    by_cases he : w ∈ F.kept (T:=T) hc hd ℓ x E
    · rw [if_pos he] at h
      obtain ⟨q,V,_,herr,hval⟩ := h
      have hp := Rate.sum Finset.univ _ (fun (i : Fin q) _ => (V i).estimate hu)
      obtain ⟨M,hM⟩ := herr.add (hp.lower (by linarith))
      refine ⟨M,?_⟩
      filter_upwards [hM] with h hm s hs
      simpa only [if_pos he,Finset.sum_sub_distrib,← Finset.smul_sum,hval s hs,
        sub_add_sub_cancel] using hm s hs
    rw [if_neg he] at h
    refine ⟨0,Eventually.of_forall fun _ s hs => ?_⟩
    simp [he,h s hs]
  have he : w ∉ F.kept (T:=T) hc hd ℓ x E := by
    intro h
    exact hw (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
  refine ⟨0,Eventually.of_forall fun _ s _ => ?_⟩
  simp [he,amount_zero B F H A C x hw]

theorem symbol_sum (hv : F.Symbols H A b hc hd x U)
    (hu : ∀ c : Y.Center, c.Valid (U c) x) :
    Rate ((r:ℝ)/2-3/4) (fun h s =>
      F.trimmed b ℓ T (adjusted_away B hc) hd.away x r h s -
        h^((r:ℝ)/2-1) • B.frozen C (s • x)) := by
  have he (E) (hE : Isolated E) : Rate ((r:ℝ)/2-3/4) (fun h s =>
      (∑ w ∈ F.kept (T:=T) hc hd ℓ x E, F.localTrace (T:=T) b hc hd x E w h s) -
      h^((r:ℝ)/2-1) • ∑ w, amount B F H A C x E w s) := by
    have ht := Rate.sum Finset.univ _ (fun w _ => F.symbol_rate H A b hc hd hv hu E hE w)
    simpa only [Finset.sum_sub_distrib,← Finset.smul_sum,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter] using ht
  unfold trimmed
  simp_rw [← amount_sum B F H A C x,Finset.smul_sum,← mul_smul_comm,
    ← Finset.sum_sub_distrib,← mul_sub]
  exact Rate.sum _ _ fun S hS => Rate.sum _ _ fun E hE => constant_rate
    (he E (CornerCutoff.erased_isolated hS hE)) _

end Mobile

def ChartCover (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n r k) : Prop :=
  ∃ (C : Cutoff) (hc : Away C) (D : Cutoff) (hd : Surrounds D (adjusted B hc))
    (P : Subdivision hn hR B.L) (Y : Mesh P) (Z : Slab) (F : Mobile Y Z)
    (ℓ : ℝ) (_ : Y.ClearMesh ℓ) (ι : Type) (b : HilbertBasis ι ℂ Ambient),
    ∀ T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1),
    ∀ H : ∀ E, Isolated E → Synced E (T E), ∃ A : Mobile.Origins B Y ℓ,
    ∀ (x : space n) (U : ∀ c : Y.Center, c.Box), F.Symbols H A b hc hd x U

theorem ChartCover.approximation (hv : ChartCover hn hR B) (h₅ : 5 ≤ n) :
    ∃ (C : Cutoff) (_ : Away C), B.Approximation C hn hR := by
  obtain ⟨C,hc,D,hd,P,Y,Z,F,ℓ,hℓ,ι,b,h⟩ := hv
  obtain ⟨T,hs,hT⟩ := F.observed_trimmed B h₅ hℓ
  let H := fun E hE => (hs E hE).some
  obtain ⟨A,hA⟩ := h T H
  refine ⟨C,hc,fun x => ?_⟩
  obtain ⟨U,hu⟩ := Y.atlas x
  have hloc := F.symbol_sum H A b hc hd (hA x U) hu
  simpa only [Rate,sub_add_sub_cancel] using
    ((hT b hc hd x).add hloc).add (B.frozen_error C hn x)

end Polygon.Transfer.NormalForm.Sectors
