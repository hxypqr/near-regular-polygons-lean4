import Polygon.OrbitSpatialCost

/-! # Rapid decay for one spatial word with two separated sheets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {w : Fin (n+1) → Fin A.count} {i : Fin (n+1)} {U : Bool → Set Cone.Rays}

def Layout.separated (A : Layout N) (p : space N)
    (w : Fin (n+1) → Fin A.count) (i : Fin (n+1)) (U : Bool → Set Cone.Rays) :=
  ∀ x ∈ A.prior w i, ∀ y ∈ A.supports (w i), ∀ e,
    physicalRays (Tail.Fan.delta p (A.edge (w i)))
      (centerFrame p (A.edge (w i)) x) (centerFrame p (A.edge (w i)) y) e ∈ U e

theorem Layout.rapid_link (A : Layout N) (hc : Away C) (hd : Away D)
    (H : W.Rapid U) (w : Fin (n+1) → Fin A.count) (i : Fin (n+1)) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Body) (p : space N), A.safe p a → A.separated p w i U →
      ∀ h t : ℝ, 0 < h → Link A.mass (A.prior w i) (A.supports (w i))
        (atStep (A.kernel K p W D h t) (A.kernel K p W C h t) w i) (B*h^j) := by
  obtain ⟨B,hB,hb⟩ := Region.waveKernel_rapid hc H j
  obtain ⟨E,hE,he⟩ := Region.waveKernel_rapid hd H j
  refine ⟨B+E,by positivity,fun K p hp hu h t hh => ?_⟩
  obtain ⟨J,hJ,hj⟩ := A.step K p W C D h t w i
  rw [hj]
  apply Region.link (by positivity) (A.le_mass (w i))
  intro x hx y hy
  have hxy := hu _ hx _ hy
  have h₁ := (hp (w i)).1
  rw [add_mul]
  rcases hJ with rfl|rfl
  · exact (hb _ h₁ _ x y hxy h t hh).trans (le_add_of_nonneg_right (by positivity))
  exact (he _ h₁ _ x y hxy h t hh).trans (le_add_of_nonneg_left (by positivity))

theorem Layout.rapid_loop (hs : A.Smooth) (hc : Away C) (hd : Away D)
    (ha : 0 < a) (H : W.Rapid U) (w : Fin (n+1) → Fin A.count) (i : Fin (n+1)) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Body) (p : space N), A.safe p a → A.separated p w i U →
      ∀ h t : ℝ, 0 < h → h ≤ 1 →
        ‖loop (A.kernel K p W D h t) (A.kernel K p W C h t) n w‖ ≤ B*h^j := by
  obtain ⟨M,hM,hm⟩ := A.cost (n:=n) W hc hd ha
  obtain ⟨B,hB,hb⟩ := A.rapid_link (a:=a) hc hd H w i (j+2*n)
  have hg : 0 ≤ ∫ y, A.mass y := integral_nonneg A.nonneg
  refine ⟨B*M^n*(∫ y, A.mass y)^(n+1),by positivity,fun K p hp hu h t hh hl => ?_⟩
  exact loop_rapid_bound (Layout.integrable hs) A.nonneg w i hh j M B
    (hb K p hp hu h t hh) (fun l _ => hm K p hp h t hh hl w l)

end Polygon.Transfer.NormalForm.Sectors
