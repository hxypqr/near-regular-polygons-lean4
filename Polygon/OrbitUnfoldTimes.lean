import Polygon.OrbitUnfoldCoverage
import Polygon.OrbitDensityMarkSum

/-! # A single origin shift for each marked copy -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff


namespace Scan

variable (U : Scan hn hR B)
    (H : ∀ E, Isolated E → Synced E (U.grid.clock E))
    (A : Mobile.Origins B U.grid.Y U.radius)

/-- All data refer to the regular polygon. A word may carry zero mass. -/
def Times (same : Fin k → Fin k → Prop) : Prop :=
  ∀ E, Isolated E → ∀ w (hw : included U.grid E w) (hp : (U.full.spot E w hw).Fixed r)
      (u) (I : U.Labels hw u), ∃ i : Fin k,
    B.first i = B.first (index U.arms hp I) ∧ B.W i = B.W (index U.arms hp I) ∧
    (∀ j, same i j → Registry.Reads B.L (U.along hw I)
      (Mobile.clockWeight U.grid.F H A E w j)) ∧
    ∀ j, ¬ same i j → ∀ᵐ t ∂volume.restrict (Icc 0 B.L),
      Mobile.clockWeight U.grid.F H A E w j t = 0

theorem covers {same : Fin k → Fin k → Prop} {N : ℕ}
    (ht : U.Times H A same) (hm : ∀ i, (Finset.univ.filter (same i)).card = N)
    (hv : ∀ i j, same i j → B.W i = B.W j ∧ B.first i = B.first j) :
    U.Covers H A N := by
  intro E he w hw hp u I
  obtain ⟨i,hf,hb,hr,ho⟩ := ht E he w hw hp u I
  refine ⟨_,hm i,?_,fun j hj => ho j (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  exact ⟨(hv i j h).2.symm.trans hf,(hv i j h).1.symm.trans hb,hr j h⟩

theorem marked {h₅ : 5 ≤ n} {T : Shear.Selection n (Shear.Axis.canonical h₅).available (Fin r)}
    {O : Fin k → Shear.Order n r (Fin r)} (hr : 3 ≤ r) (hk : 0 < k)
    (hg : ∀ i, (O i).legal T.F) (hc : Shear.Core.Complete T.F O)
    {V : Scan hn hR (Shear.Order.family O T h₅ hr hk hg)}
    {A : PhysicalSamples (Shear.Order.family O T h₅ hr hk hg) V.Q V.radius V.grid.clock}
    (ha : V.Registered A)
    (ht : V.Times A.ordered (A.origins V.grid.Y) (Shear.Mark.Cyclic h₅ T O)) :
    V.Local A.ordered (A.origins V.grid.Y) (Shear.Mark.multiplicity h₅ T:ℝ)⁻¹ :=
  V.from_cover ha (Shear.Mark.multiplicity_pos h₅ T)
    (V.covers _ _ ht (Shear.Mark.card h₅ T O hg hc)
      (fun _ _ h => Shear.Mark.invariant h₅ T O hr hk hg h))

open Hexagon Hexagon.Physical
theorem hex_times {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {V : Scan hn hR (Hexagon.Physical.family (trials_pos j))}
    {A : HexSamples V.Q V.radius V.grid.clock} (ha : HexFitted A)
    (ht : V.Times A.ordered (A.origins V.grid.Y V.step) Eq) :
    V.Local A.ordered (A.origins V.grid.Y V.step) 1 :=
  V.hex_cover ha (V.covers _ _ ht (fun i => by
    exact Finset.card_eq_one.mpr ⟨i,by ext j; simp [eq_comm]⟩)
    (fun _ _ h => by cases h; exact ⟨rfl,rfl⟩))

end Scan

end Polygon.Transfer.NormalForm.Sectors.Unfold
