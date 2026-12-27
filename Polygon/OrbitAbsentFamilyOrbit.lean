import Polygon.OrbitAbsentFamilyCurve
/-! # A full cyclic recording of an arbitrary physical circuit family -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical Fin.CommRing
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {σ L : ℝ} {hn : 3 ≤ n} {hR : Regular n R}
namespace FamilyCurve
open Shear Shear.Billiard

def span (D : Circuit n m) (l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range l, (D.legs (i : Fin m)).length 0

def cycle (D : Circuit n m) (f : Fin m → ℝ → Plane) : ℕ → ℝ → Plane
  | 0 => f 0
  | l+1 => HexCurve.glue (cycle D f l) (f (↑(l+1) : Fin m)) (span D (l+1))

structure Follows (σ : ℝ) (R : Body) (D : Circuit n m) (L : ℝ) (F : ℝ → Plane) : Prop where
  length : totalLength D.legs 0 = L
  route : ∃ f : Fin m → ℝ → Plane, (∀ i, Along R (D.legs i) (f i)) ∧ F = cycle D f (m-1)
  chain : Chain σ R (D.legs 0).start (D.legs 0).start L F

lemma cycle_chain (D : Circuit n m) (f : Fin m → ℝ → Plane)
    (hh : ∀ i, Chain σ R (D.legs i).start (D.legs i).finish ((D.legs i).length 0) (f i))
    (l : ℕ) :
    Chain σ R (D.legs 0).start (D.legs (↑(l+1) : Fin m)).start
      (span D (l+1)) (cycle D f l) := by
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
    exact ih.join h

theorem periodic_curve (hn : 3 ≤ n) (hR : Regular n R) (D : Circuit n m)
    (h : ∀ i, Trajectory R (D.legs i) 0) (hl : totalLength D.legs 0 = L)
    (hs : ∀ i, σ ≤ (D.legs i).length 0) :
    ∃ F, Follows σ R D L F := by
  choose f hf ha using fun i => along hn hR (h i)
  refine ⟨_,hl,⟨f,hf,rfl⟩,?_⟩
  have he := cycle_chain D f (fun i => (ha i).chain (hs i)) (m-1)
  have hm : 0 < m := NeZero.pos _
  have hml : span D m = L := by
    rw [← hl,totalLength,span]
    exact (Fin.sum_univ_eq_sum_range (fun i => (D.legs (i : Fin m)).length 0) m).symm.trans
      (Finset.sum_congr rfl (fun i _ => by simp))
  rw [Nat.sub_add_cancel hm,Fin.natCast_self,hml] at he
  exact he

def Physical (R : Body) (B : CircuitFamily n m k) :=
  ∀ i j, Trajectory R ((B.circuits i).legs j) 0

theorem family_curves (hn : 3 ≤ n) (hR : Regular n R) {B : CircuitFamily n m k}
    (h : Physical R B) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ F : Fin k → ℝ → Plane, ∀ i, Follows σ R (B.circuits i) B.L (F i) := by
  have hh : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i j, u < ((B.circuits i).legs j).length 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_lt_nhds ((B.circuits i).length_pos j)
  obtain ⟨σ,hσ,hσ'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  choose F hF using fun i => periodic_curve hn hR (B.circuits i) (h i) (B.common i)
    (fun j => (hσ' i j).le)
  exact ⟨σ,hσ,F,hF⟩

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
