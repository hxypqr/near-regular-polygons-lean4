import Polygon.OrbitSpatialCompact
import Polygon.OrbitSpatialSparse

/-! # A mesh subordinate to any open cover of the candidate paths -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

open Metric
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P)

lemma Mesh.prior_eq (w : Y.Word) (i : Fin (P.n+1)) :
    Y.A.prior w i = Y.A.supports (w (previous i)) := by
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [Layout.prior,previous,predecessor,Fin.cases_succ,Fin.cases_zero]

theorem Mesh.exclude (hl : P.t-Y.ε < Y.W.lo) (hu : Y.W.hi < P.t+Y.ε)
    (w : Y.Word) (he : Exclude (Y.A.edge ∘ w) P.t Y.ε (Y.A.c ∘ w)) :
    Y.miss w := by
  obtain ⟨i,U,hW,h⟩ := he
  refine ⟨i,U,hW _ hl hu,?_⟩
  filter_upwards [h] with z hz
  intro x hx y hy
  rw [Y.prior_eq w i] at hx
  exact hz _ (Y.fine.support _ hx) _ (Y.fine.support _ hy)

theorem Subdivision.localize_of_exclusion (P : Subdivision hn hR L) {ι : Type}
    (H : (Fin (P.n+1) → Fin N) → (Fin (P.n+1) → Plane) → Prop)
    (hH : ∀ e x, (∀ i, x i ∈ (body hn hR 0).pts) → Walk advance P.t x → ¬ H e x →
      ∀ᶠ w : ℝ × (Fin (P.n+1) → Plane) in 𝓝 (0,x), Exclude e P.t w.1 w.2)
    (U : (Fin (P.n+1) → Fin N) → ι → Set (Fin (P.n+1) → Plane))
    (ho : ∀ e i, IsOpen (U e i))
    (hc : ∀ e x, (∀ i, x i ∈ (body hn hR 0).pts) → Walk advance P.t x →
      H e x → ∃ j, x ∈ U e j) {η : ℝ} (hη : 0 < η) :
    ∃ Y : Mesh P, Y.ε < η ∧ P.t-Y.ε < Y.W.lo ∧ Y.W.hi < P.t+Y.ε ∧
      ∀ w ∈ Y.retained, ∃ j, ∀ x : Fin (P.n+1) → Plane,
        (∀ i, x i ∈ Y.A.supports (w i)) → x ∈ U (Y.A.edge ∘ w) j := by
  classical
  have hh := (cover_of_exclusion _ P.t H hH U ho hc).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hu := (eventually_lt_nhds (lt_min hη (P.pos.trans P.short))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨ε,hε,hl,h⟩ :=
    ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and (hu.and hh)).exists
  obtain ⟨A,H⟩ := P.fine ε hε (lt_min_iff.mp hl).2.le
  obtain ⟨V,hs,h₁,h₂,h₃⟩ := narrow H.smooth P.pos P.short hε
  let Y : Mesh P := ⟨A,ε,hε,H,V,hs,h₃⟩
  refine ⟨Y,(lt_min_iff.mp hl).1,h₁,h₂,fun w hw => ?_⟩
  obtain ⟨hw,hmiss⟩ := Finset.mem_filter.mp hw
  have hw' : Possible A P.t w := by
    have ha := (Finset.mem_filter.mp hw).2
    rw [abs_of_pos P.pos] at ha
    exact ha
  rcases h (A.c ∘ w) (fun i => interior_subset (H.centers _)) (H.walk hw') (A.edge ∘ w)
    with ⟨j,hj⟩|he
  · refine ⟨j,fun x hx => hj (Metric.mem_closedBall.mpr ?_)⟩
    exact (dist_pi_le_iff hε.le).mpr fun i => Metric.mem_closedBall.mp (H.support _ (hx i))
  exact (hmiss (Y.exclude h₁ h₂ w he)).elim

theorem Subdivision.localize (P : Subdivision hn hR L) {ι : Type}
    (U : (Fin (P.n+1) → Fin N) → ι → Set (Fin (P.n+1) → Plane))
    (ho : ∀ e i, IsOpen (U e i))
    (hc : ∀ e x, (∀ i, x i ∈ (body hn hR 0).pts) → Walk advance P.t x →
      Candidate e P.t x → ∃ j, x ∈ U e j) {η : ℝ} (hη : 0 < η) :
    ∃ Y : Mesh P, Y.ε < η ∧ P.t-Y.ε < Y.W.lo ∧ Y.W.hi < P.t+Y.ε ∧
      ∀ w ∈ Y.retained, ∃ j, ∀ x : Fin (P.n+1) → Plane,
        (∀ i, x i ∈ Y.A.supports (w i)) → x ∈ U (Y.A.edge ∘ w) j := by
  exact P.localize_of_exclusion (fun e x => Candidate e P.t x)
    (fun _ _ _ _ h => not_candidate hn h) U ho hc hη

end Polygon.Transfer.NormalForm.Sectors
