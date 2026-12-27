import Polygon.OrbitMobileBound
import Polygon.OrbitMobileTraceBand
import Polygon.OrbitMobileFrozen

/-! # Recovering the wave estimate from a finite cover of moving words -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


open MeasureTheory Hexagon.Packet CornerRate
open scoped ContDiff


open Hexagon.Packet.Spectral.Charts
variable {r : ℕ} [NeZero r] {Z : Slab} {C D : Cutoff}
    {B : CircuitFamily n r k} {x : space n}

namespace Mesh

/-- A localized oscillatory integral. Even on higher-order sheets the reference
integral needs no prior bound. -/
structure Piece (Y : Mesh P) (U : ∀ c : Y.Center, c.Box) (x : space n) (r : ℕ) where
  c : Y.Center
  a : c.Symbol
  reg : c.Smooth (U c) a
  enough : r ≤ c.order

namespace Piece
variable {U : ∀ c : Y.Center, c.Box} (T : Y.Piece U x r)
def mass := T.c.mass x T.a
def value (s : ℝ) := if T.c.order = r then T.c.lead (U T.c) x T.a s else 0

omit [NeZero r] in
theorem estimate (hu : ∀ c : Y.Center, c.Valid (U c) x) :
    Rate ((r:ℝ)/2-1/2) (fun h s => T.mass h s - h^((r:ℝ)/2-1) • T.value s) := by
  have hm := hu T.c T.a T.reg
  have hle : (r:ℝ) ≤ T.c.order := by exact_mod_cast T.enough
  have he := hm.lower (show (r:ℝ)/2-1/2 ≤ (T.c.order:ℝ)/2 by linarith)
  rcases T.enough.eq_or_lt with h | h
  · simpa only [mass,value,if_true,← h] using he
  have hlt : (r:ℝ) + 1 ≤ T.c.order := by exact_mod_cast h
  simpa only [mass,value,if_neg h.ne',smul_zero,sub_zero] using
    ((hu T.c).mass_rate T.reg).lower (show (r:ℝ)/2-1/2 ≤ (T.c.order:ℝ)/2-1 by linarith)

end Piece

end Mesh

/-- For every choice of reference boxes the retained physical words are
to be partitioned into smooth localized amplitudes. The identification of
the leading coefficient concerns only their restrictions at h=0. -/
def LocalCover (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n r k) : Prop :=
  ∃ (C : Cutoff) (hc : Away C) (D : Cutoff), Surrounds D (adjusted B hc) ∧
    ∃ (P : Subdivision hn hR B.L) (Y : Mesh P) (Z : Slab) (F : Mobile Y Z)
      (ι : Type) (b : HilbertBasis ι ℂ Ambient),
    ∀ (x : space n) (U : ∀ c : Y.Center, c.Box),
      ∃ (q : ℕ) (T : Fin q → Y.Piece U x r),
      Rate ((r:ℝ)/2-3/4) (fun h s => (∑ w : Y.Word,
        spatialTrace b (F.bandProduct (h • s • x) (adjusted B hc) D h w)) -
          ∑ i, (T i).mass h s) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∑ i, (T i).value s = B.frozen C (s • x)

theorem LocalCover.approximation (H : LocalCover hn hR B) :
    ∃ (C : Cutoff) (_ : Away C), B.Approximation C hn hR := by
  obtain ⟨C,hc,D,hd,P,Y,Z,F,ι,b,cover⟩ := H
  refine ⟨C,hc,fun x => ?_⟩
  obtain ⟨U,hu⟩ := Y.atlas x
  obtain ⟨q,T,hsplit,hsum⟩ := cover x U
  have hloc := Rate.sum Finset.univ _ (fun (i : Fin q) _ => (T i).estimate hu)
  obtain ⟨A,hA⟩ := (hsplit.add (hloc.lower (by linarith))).add (B.frozen_error C hn x)
  refine ⟨A,?_⟩
  filter_upwards [hA,F.observed_trace B b hc hd x] with h ha ho s hs
  rw [ho s hs]
  simpa only [Finset.sum_sub_distrib,← Finset.smul_sum,hsum s hs,sub_add_sub_cancel] using ha s hs

end Polygon.Transfer.NormalForm.Sectors
