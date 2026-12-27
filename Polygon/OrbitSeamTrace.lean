import Polygon.OrbitSeamAssembly
import Polygon.OrbitActualCycles

/-! # From pointwise branch identities to the actual local trace
The error follows from expanding the image kernels, integrating across
full side disks and repeated integration by parts. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Longitudinal CornerPlan Coherent.Moving Metric
open scoped Classical ContDiff
variable {n k r : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {x : space n} {U : ∀ c : Y.Center, c.Box}

namespace Mobile
open Mesh
variable {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {C D : Cutoff}
    {ι : Type} {X : Fin (S.degree+1) → Plane} {J : Finset (Fin (S.degree+1))}
    {V : Y.SeriesBundle Z S w J} {d ρ : ℝ} {q : ℕ} {A : Fin q → Y.Piece U x r}

variable (F : Mobile Y Z)

def sumField (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (V : Y.SeriesBundle Z S w J) (C D : Cutoff) (x : space n) (k : ℕ)
    (h s : ℝ) (v : CycleSpace S.degree) :=
  ∑ l ∈ Y.mixedLabels S w X J, slotScale S J h *
    F.cyclicField S w X J V l C D (domain hn hR x h s) (truncationOrder S k) (h • s • x) h v

theorem sumField_rate (h₅ : 5 ≤ n) (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (H : Surrounds D C) (hx : Y.Centered S w X d)
    (hp : Beam.MixedPrepared (beams (Y.A.edge ∘ w) (elapsed P S) X) J ρ d)
    (hw : Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) X) ρ (Y.slotApertures Z S))
    (V : Y.SeriesBundle Z S w J) (x : space n) (q : ℝ) (hk : q ≤ k) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      ∫ v, F.sumField S w X J V C D x k h s v) := by
  obtain ⟨B,hB⟩ := F.cyclic_expansion h₅ b hc H hx hp hw V x q hk
  have ha : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l ∈ Y.mixedLabels S w X J, ∀ s ∈ Icc (0:ℝ) 1,
      Integrable (F.cyclicField S w X J V l C D (domain hn hR x h s)
        (truncationOrder S k) (h • s • x) h) := by
    rw [eventually_all_finset]
    intro l _
    filter_upwards [(F.cyclic_estimate S w X J V l h₅ H x k).choose_spec.2] with h hh s hs
    exact (hh s hs).1
  refine ⟨B,?_⟩
  filter_upwards [hB,ha] with h hh ht s hs
  unfold sumField
  rw [integral_finsetSum _ (fun l hl => ((ht l hl s hs).const_mul (slotScale S J h)))]
  simp_rw [integral_const_mul]
  exact hh s hs

/-- A size computed from the unperturbed reference configuration,
before any spatial masks, deformation direction or frequency bands. -/
theorem width_exists {e : Fin (S.degree+1) → Fin n} {a : ℝ} (h₅ : 5 ≤ n)
    (ha : 0 < a) (hx : Reference P a S e X) :
    ∃ d : ℝ, 0 < d ∧ MixedControl hn hR e (elapsed P S) X d ∧
      ∀ i, i ∉ directSet e (elapsed P S) X → CornerPlan.Strict e X i →
        (beams e (elapsed P S) X i).StrictReady d := by
  obtain ⟨τ,hτ,hs⟩ := strict_tolerance P ha (fun _ _ _ => 1) (fun _ _ _ _ => zero_lt_one)
  obtain ⟨d,⟨hd,hd'⟩,hm⟩ := (((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((eventually_le_nhds (hτ S e X hx).1).filter_mono nhdsWithin_le_nhds)).and
    ((hx.mixed_control h₅ ha).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨d,hd,hm,fun i hi h => hs S e X hx d ⟨hd,hd'⟩ i ?_ h⟩
  exact not_ne_iff.mp (fun he => hi ((mem_directSet _ _ _ _).mpr he))

structure WindowData (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) where
  center : Fin (S.degree+1) → Plane
  clearance : ℝ
  high : 5 ≤ n
  pos : 0 < clearance
  reference : Reference P clearance S (Y.A.edge ∘ w) center
  near : Y.Centered S w center (width_exists high pos reference).choose
  short : Y.ShortPair Z (width_exists high pos reference).choose
  support : ∀ i, Y.A.supports (w i) ⊆ closedBall (center i) (width_exists high pos reference).choose
  legal : ∀ i, i ∉ directSet (Y.A.edge ∘ w) (elapsed P S) center →
    CornerPlan.Strict (Y.A.edge ∘ w) center i

def WindowData.direct (W : WindowData Y Z S w) :=
  directSet (Y.A.edge ∘ w) (elapsed P S) W.center

theorem WindowData.strict (W : WindowData Y Z S w) :
    ∀ i, i ∉ W.direct → Y.Shielded Z S w i := by
  intro i hi
  have h := (width_exists W.high W.pos W.reference).choose_spec.2.2 i hi (W.legal i hi)
  obtain ⟨V,hv,hr⟩ := h
  refine ⟨_,V,(W.short.narrow le_rfl S w W.center i).1,hv,?_⟩
  filter_upwards [hr] with z hz x hx y hy
  exact hz x (W.support _ hx) y (W.support _ hy)

def WindowData.series (W : WindowData Y Z S w) : Y.SeriesBundle Z S w W.direct :=
  seriesBundle (J:=W.direct) W.strict

/- All inputs are geometric or pointwise. There is no assumed trace
bound, identification of integrals or estimate of a remainder. -/
set_option maxHeartbeats 1500000 in
structure Branches (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (C D : Cutoff) (x : space n) {q : ℕ} (A : Fin q → Y.Piece U x r) where
  W : WindowData Y Z S w
  order : ℕ
  enough : (r:ℝ)/2-3/4 ≤ order
  expansion : Seam.Assembly w A
    (F.sumField S w W.center W.direct W.series C D x order)

variable {F}
set_option maxHeartbeats 1200000 in
theorem Branches.trace (B : F.Branches S w C D x A) (h₅ : 5 ≤ n)
    (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (H : Surrounds D C) :
    Rate ((r:ℝ)/2-3/4) (fun h s =>
      spatialTrace b (F.product (h • s • x) hc H.away h S w) - ∑ i, (A i).mass h s) := by
  have h₁ := F.sumField_rate (J:=B.W.direct) h₅ b hc H B.W.near
    (width_exists B.W.high B.W.pos B.W.reference).choose_spec.2.1.1
    (B.W.short.narrow le_rfl S w B.W.center) B.W.series x _ B.enough
  simpa only [sub_add_sub_cancel] using h₁.add (B.expansion.estimate _)

end Mobile

end Polygon.Transfer.NormalForm.Sectors
