import Polygon.OrbitStageJoin
import Polygon.OrbitStageUnroll

/-! # Uniform short paths for every recorded circuit -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Ray
open HexCurve (glue)
open scoped Fin.CommRing
variable {p q r v u : Plane} {a b c s t : ℝ} {f g V W : ℝ → Plane}


open FamilyCurve (cycle span Follows)
variable [NeZero m] {σ τ : ℝ} {D : Circuit n m}

lemma cycle_motion (hn : 3 ≤ n) (hR : Regular n R) (D : Circuit n m) (f : Fin m → ℝ → Plane)
    (hh : ∀ i, ∃ V, Motion n R (tip (D.legs i).start) (tip (D.legs i).finish)
      ((D.legs i).length 0) 1 (f i) V)
    (l : ℕ) :
    ∃ V, Motion n R (tip (D.legs 0).start) (tip (D.legs (↑(l+1) : Fin m)).start)
      (span D (l+1)) 1 (cycle D f l) V := by
  have hj (i : ℕ) : (D.legs (i : Fin m)).finish = (D.legs (↑(i+1) : Fin m)).start := by
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using D.joins ((i:Fin m)+1)
  induction l with
  | zero =>
    have h := hh 0
    rw [show (D.legs 0).finish = (D.legs (↑(0+1 : ℕ) : Fin m)).start by
      simpa only [Nat.cast_zero] using hj 0] at h
    simpa only [span, Nat.zero_add,Finset.sum_range_one,Nat.cast_zero,cycle] using h
  | succ l ih =>
    have h := hh (↑(l+1) : Fin m)
    rw [hj (l+1)] at h
    rw [show span D (l+1+1) = span D (l+1) + (D.legs (↑(l+1) : Fin m)).length 0 by
      exact Finset.sum_range_succ _ _,cycle]
    obtain ⟨V,hV⟩ := ih
    obtain ⟨W,hW⟩ := h
    exact ⟨_,hV.join hW ((regular hn hR).vertex_frontier _).2⟩

lemma recorded_unique {u : List (Fin n)} (hf : FamilyCurve.Recorded R q u p v a f) (hg : FamilyCurve.Recorded R q u p v a g) : f = g := by
  induction u generalizing p v a f g with
  | nil => exact hf.2.2.trans hg.2.2.symm
  | cons j l ih =>
    obtain ⟨s,f,hf,_,he,rfl⟩ := hf
    obtain ⟨t,g,hg,_,he',rfl⟩ := hg
    cases hf.unique hg
    rw [ih he he']


theorem unique (h : Follows σ R D L f) (h' : Follows τ R D L g) : f = g := by
  obtain ⟨i,hi,rfl⟩ := h.route
  obtain ⟨j,hj,rfl⟩ := h'.route
  have he : i = j := by
    funext l
    obtain ⟨x,hx,hx'⟩ := hi l
    obtain ⟨y,hy,hy'⟩ := hj l
    rw [hx',hy',recorded_unique hx hy]
  rw [he]

theorem loop (h₅ : 5 ≤ n) (hR : Regular n R) (h : Follows σ R D L f) :
    ∀ᶠ d in 𝓝 (0:ℝ), LocalPath n R L d f := by
  have hn : 3 ≤ n := Nat.le_trans (by decide : 3 ≤ 5) h₅
  have hl := h.length
  obtain ⟨g,hg,rfl⟩ := h.route
  obtain ⟨V,hV⟩ := cycle_motion hn hR D g (fun i => along h₅ hR (hg i)) (m-1)
  have hm : 0 < m := NeZero.pos _
  have hml : span D m = L := by
    rw [← hl,totalLength,span]
    exact (Fin.sum_univ_eq_sum_range (fun i => (D.legs (i : Fin m)).length 0) m).symm.trans
      (Finset.sum_congr rfl (fun i _ => by simp))
  rw [Nat.sub_add_cancel hm,Fin.natCast_self,hml] at hV
  exact hV.loop ((regular hn hR).vertex_frontier _).2

theorem small_circuit (h₅ : 5 ≤ n) (hR : Regular n R) (D : Circuit n m) (L : ℝ) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ σ f, Follows σ R D L f → LocalPath n R L d f := by
  by_cases h : ∃ σ f, Follows σ R D L f
  · obtain ⟨σ,f,h⟩ := h
    filter_upwards [loop h₅ hR h] with d hp τ g hg
    exact unique h hg ▸ hp
  exact Eventually.of_forall fun _ σ f hf => (h ⟨σ,f,hf⟩).elim

theorem fitting (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hR : Regular n R)
    (B : CircuitFamily n m k) :
    ∃ d : ℝ, 0 < d ∧ ∀ P : Subdivision hn hR B.L, P.t+P.t < d →
      ∀ {ℓ T} (A : PhysicalSamples B P ℓ T), Fitted A := by
  have hu := eventually_all.mpr fun i => small_circuit h₅ hR (B.circuits i) B.L
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff_ball.mp hu
  refine ⟨d,hd,fun P hp {ℓ T} A => fit (A:=A) (fun i => ?_)⟩
  refine hh _ ?_ i A.gap _ (A.physical i)
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (add_pos P.pos P.pos)]
  exact hp

end Stage
end Polygon.Transfer.NormalForm.Sectors
