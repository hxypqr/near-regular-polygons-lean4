import Polygon.OrbitSpatialMixedControl

/-! # Choose mixed image tolerances before selecting the common spatial mesh -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Billiard CornerRate Cone.Slab Cone.Slab.Slice
open scoped ContDiff
variable {k : ℕ}


def RefinesMixed (P : Subdivision hn hR L) (r : ℝ) (ρ σ : Accuracy P) :=
  ∀ S e X, Reference P r S e X → 0 < σ S e X ∧ σ S e X < ρ S e X ∧
    σ S e X < P.radius/2 ∧ MixedControl hn hR e (elapsed P S) X (σ S e X)

theorem mixed_accuracy (h₅ : 5 ≤ N) (hr : 0 < r) (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P r S e X → 0 < ρ S e X) :
    ∃ σ, RefinesMixed P r ρ σ := by
  have he (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin N)
      (X : Fin (S.degree+1) → Plane) :
      ∃ d : ℝ, Reference P r S e X → 0 < d ∧ d < ρ S e X ∧
        d < P.radius/2 ∧ MixedControl hn hR e (elapsed P S) X d := by
    by_cases h : Reference P r S e X
    · have hp := (eventually_lt_nhds (hρ S e X h)).and
        ((eventually_lt_nhds (half_pos (P.pos.trans P.short))).and (h.mixed_control h₅ hr))
      obtain ⟨d,h₁,h₂⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
        (hp.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨d,fun _ => ⟨h₁,h₂⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose σ hs using he
  exact ⟨σ,hs⟩

end Polygon.Transfer.NormalForm.Sectors

