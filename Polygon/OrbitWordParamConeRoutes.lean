import Polygon.OrbitWordParamConeCalibrated

/-! # The actual finite trace over ordered sequences of marked sectors -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor Finset
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

theorem ordered_expansion {E ι : Type} [Semiring E] [Fintype ι] (A : ι → E) (j : ℕ) :
    (∑ i, A i)^j = ∑ p : Fin j → ι, (List.ofFn (fun i => A (p i))).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    let e : ι × (Fin j → ι) ≃ (Fin (j+1) → ι) :=
      ⟨fun b => Fin.cons b.1 b.2,fun f => (f 0,fun i => f i.succ),by
        rintro ⟨u,v⟩;simp,by
        intro f;funext i;cases i using Fin.cases <;> simp⟩
    rw [pow_succ',ih,← Equiv.sum_comp e (fun p => (List.ofFn (fun i => A (p i))).prod),
      Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [List.ofFn_succ,List.prod_cons]
    simp [e]

namespace Setup

variable {N k r d : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily N r k} {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}
    (S : Setup hn hR hc B)

abbrev Route := Fin S.steps → Fin S.mesh.count

def factor (z : space N) (h : ℝ) (i : Fin S.mesh.count) :
    Operators (Mass (body hn hR z)) :=
  restrictTo (body hn hR z)
    (padded (S.domains z i) (nested (S.domains z i) S.band h S.time) * (S.mesh.m i).multiplier)

theorem step_eq (z : space N) (h : ℝ) :
    S.step z h = ∑ i, S.factor z h i := by
  ext1 v
  simp only [step,Layout.half,factor,restrictTo,ContinuousLinearMap.comp_apply,
    _root_.sum_apply,map_sum]

def routeTrace (x : space N) (h s : ℝ) (p : S.Route) :=
  bandTrace (domain hn hR x h s) (adjusted B hc) h
    (List.ofFn (fun i => S.factor (h • s • x) h (p i))).prod

theorem routes (x : space N) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    S.trace x h s = ∑ p, S.routeTrace x h s p := by
  rw [trace,step_eq,ordered_expansion]
  exact bandTrace_sum (body hn hR (h • s • x)) (adjusted B hc) hh univ
    (fun p : S.Route => (List.ofFn (fun i => S.factor (h • s • x) h (p i))).prod)

abbrev Assignment (d : ℕ) := S.Route → Fin k ⊕ Fin d

def block (x : space N) (c : S.Assignment d) (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ p with c p = i, S.routeTrace x h s p

theorem split (x : space N) (c : S.Assignment d) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    S.trace x h s = (∑ i, S.block x c (.inl i) h s) + ∑ i, S.block x c (.inr i) h s := by
  have he := Finset.sum_fiberwise Finset.univ c (S.routeTrace x h s)
  rw [Fintype.sum_sum_type] at he
  exact (S.routes x hh s).trans he.symm

end Setup
end Polygon.Transfer.NormalForm.Sectors
