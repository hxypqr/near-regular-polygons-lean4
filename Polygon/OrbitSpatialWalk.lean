import Polygon.OrbitSpatialTube
import Polygon.OrbitHexWaveSommerfeldLinks

/-! # Every reachable operator cycle is localized in a single open set -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Metric
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

variable {a : Type} {n : ℕ}

def advance (i : Fin (n+1)) : Fin (n+1) :=
  Fin.lastCases 0 (fun j => j.succ) i

lemma links_step {P : a → a → Prop} (n : ℕ) (w : Fin (n+1) → a)
    (h : links P P n w) (j : Fin n) : P (w j.castSucc) (w j.succ) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases n with
    | zero =>
      have hj : j = 0 := by omega
      subst j
      exact h
    | succ n =>
      rw [links] at h
      refine Fin.cases h.1 (fun k => ?_) j
      exact ih (Fin.tail w) h.2 k

theorem cyclic_step {P : a → a → Prop} {w : Fin (n+1) → a}
    (h : Window.cyclic P P n w) (i : Fin (n+1)) : P (w i) (w (advance i)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [advance] using h.2
  · simpa [advance] using links_step n w h.1 j

variable {hn : 3 ≤ N} {hR : Regular N R} {t : ℝ}

def Possible (A : Layout N) (t : ℝ) (w : Fin (n+1) → Fin A.count) :=
  let L := fun i j => Reach (A.m i) (A.m j) t
  Window.cyclic L L n w

theorem Fine.walk (H : Fine hn hR A ρ ε)
    {w : Fin (n+1) → Fin A.count} (h : Possible A t w) :
    Walk advance (t+2*ε) (A.c ∘ w) := by
  intro i
  obtain ⟨x,hx,y,hy,hd⟩ := cyclic_step h i
  have h₀ := Metric.mem_closedBall.mp (H.support _ hx)
  have h₁ := Metric.mem_closedBall.mp (H.support _ hy)
  rw [dist_comm] at h₁
  refine (dist_triangle _ y _).trans ?_
  simp only [Function.comp_apply]
  linarith [dist_triangle y x (A.c (w i))]

def Located (A : Layout N) (n : ℕ) (t : ℝ) {ι : Type}
    (U : ι → Set (Fin (n+1) → Plane)) :=
  ∀ w : Fin (n+1) → Fin A.count, Possible A t w →
    ∃ j, ∀ x : Fin (n+1) → Plane, (∀ i, x i ∈ tsupport (A.m (w i)).f) → x ∈ U j

theorem cover_walks (hn : 3 ≤ N) (hR : Regular N R) (ρ : ℝ) {ι : Type}
    (U : ι → Set (Fin (n+1) → Plane)) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, (∀ i, x i ∈ (body hn hR 0).pts) → Walk advance t x → ∃ j, x ∈ U j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A, Fine hn hR A ρ ε → Located A n t U := by
  filter_upwards [(compact_walks _ _ _ U ho hc).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε he hε A H w hw
  obtain ⟨j,hj⟩ := he (A.c ∘ w) (fun i => interior_subset (H.centers _)) (H.walk hw)
  refine ⟨j,fun x hx => hj (Metric.mem_closedBall.mpr ?_)⟩
  change 0 < ε at hε
  exact (dist_pi_le_iff hε.le).mpr fun i => Metric.mem_closedBall.mp (H.support _ (hx i))

end Polygon.Transfer.NormalForm.Sectors
