import Polygon.OrbitSpatialStationaryTerms

/-! # Propagate radial tolerances through the time subdivision -/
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

open Shear Shear.Axis CornerPlan
variable {m j : ℕ} [NeZero m] {h₅ : 5 ≤ N}
    {B : Shear.Selection N (canonical h₅).available (Fin m)}
    {O : Fin j → Order N m (Fin m)}

variable {S : Window.Schedule (P.n+1)} {X : Fin (S.degree+1) → Plane}
    {e : Fin (S.degree+1) → Fin N} {l : Fin (S.degree+1) → Beam.Image}
    {d η : ℝ} {Y : Mesh P} {Z : Slab} {σ : Accuracy P}



theorem radial_accuracy
    (ha : ∀ S e X, Reference P r S e X → ∃ a : ℝ, 0 < a ∧ RadialControl P r S e X a)
    (ρ : Accuracy P) (hρ : ∀ S e X, Reference P r S e X → 0 < ρ S e X) :
    ∃ τ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < τ S e X ∧ τ S e X ≤ ρ S e X) ∧
      Mesh.FitsRadial P r τ := by
  have he (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin N)
      (X : Fin (S.degree+1) → Plane) :
      ∃ d : ℝ, Reference P r S e X → (0 < d ∧ d ≤ ρ S e X) ∧ RadialControl P r S e X d := by
    by_cases h : Reference P r S e X
    · obtain ⟨a,ha',hc⟩ := ha S e X h
      exact ⟨min a (ρ S e X),fun _ => ⟨⟨lt_min ha' (hρ S e X h),min_le_right _ _⟩,
        fun l hl h₁ h₂ => (hc l hl h₁ h₂).mono (min_le_left _ _)⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose τ hs using he
  exact ⟨τ,fun S e X h => (hs S e X h).1,fun S e X h => (hs S e X h).2⟩

end Polygon.Transfer.NormalForm.Sectors

