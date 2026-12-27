import Polygon.OrbitSpatialDirectControl

/-! # Fit the direct estimates to any prescribed family of reference neighborhoods -/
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


def FitsDirect (P : Subdivision hn hR L) (r : ℝ) (σ : Accuracy P) :=
  ∀ S e X, Reference P r S e X → DirectArrival e (elapsed P S) X →
    DirectControl hn hR e (elapsed P S) X (σ S e X)

theorem direct_accuracy (h₅ : 5 ≤ N) {m : ℕ} {A : Piece N → Prop}
    (B : Shear.Selection N A (Fin m)) (hm : 3 ≤ m)
    {P : Subdivision hn hR (∑ j, B.length j)} (hr : 0 < r)
    (ρ : Accuracy P) (hρ : ∀ S e X, Reference P r S e X → 0 < ρ S e X) :
    ∃ σ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < σ S e X ∧ σ S e X < ρ S e X) ∧
      FitsDirect P r σ := by
  classical
  have he (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin N)
      (X : Fin (S.degree+1) → Plane) :
      ∃ d : ℝ, Reference P r S e X → (0 < d ∧ d < ρ S e X) ∧
        (DirectArrival e (elapsed P S) X → DirectControl hn hR e (elapsed P S) X d) := by
    by_cases h : Reference P r S e X
    · have hp := hρ _ _ _ h
      by_cases hd : DirectArrival e (elapsed P S) X
      · have hm' := ((eventually_lt_nhds hp).and
          (h.control h₅ B hm hr hd)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
        obtain ⟨d,hd₀,hd₁,hc⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from
          self_mem_nhdsWithin).and hm').exists
        exact ⟨d,fun _ => ⟨⟨hd₀,hd₁⟩,fun _ => hc⟩⟩
      exact ⟨_,fun _ => ⟨⟨half_pos hp,half_lt_self hp⟩,fun he => (hd he).elim⟩⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose σ hs using he
  exact ⟨σ,fun S e X h => (hs S e X h).1,fun S e X h => (hs S e X h).2⟩

end Polygon.Transfer.NormalForm.Sectors

