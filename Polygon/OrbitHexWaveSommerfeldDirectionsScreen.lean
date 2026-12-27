import Polygon.OrbitHexWaveSommerfeldDirectionsPlane
import Polygon.OrbitRouteBearingWindows

/-! The finite bearing list and the physical angular cutoff. Both the
cutoff and its complement have spatial derivatives at the angular scale. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral OrbitMark OrbitFactor
open scoped ContDiff
variable {n J : ℕ} [NeZero n] {a b : ℝ} {S : Finset ℝ}

lemma angleMask_profile (hS : S.card ≤ J) (ha : 0 < a) :
    ∃ w : Strict.Profile (4*(J:ℝ)*a), w.f = angleMask S a := by
  have hi := (Strict.combine_windows ha (Strict.cap_jets.choose_spec _ ha) S).choose_spec
  have h : 4*(S.card:ℝ)*a ≤ 4*(J:ℝ)*a := by gcongr
  refine ⟨⟨angleMask S a,angleMask_range S a,?_,?_⟩,rfl⟩
  · rw [angleMask,dif_pos ha]
    exact hi.2.1
  rw [angleMask,dif_pos ha]
  exact hi.2.2.1.trans h

theorem directionMask_jets {r : ℝ} (hr : 0 < r) (R : ℝ) (J k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℝ, S.card ≤ J → ∀ a ∈ Ioc (0:ℝ) 1,
      ∀ (z : space n) (i : Fin n) (x : Plane), ∀ δ ∈ Ioo (0:ℝ) π,
        centerFrame z i x ∈ Sector.cone δ → r ≤ ‖centerFrame z i x‖ →
        ‖centerFrame z i x‖ ≤ R →
        ‖iteratedFDeriv ℝ k (directionMask z i S a).f x‖ ≤ C*(a⁻¹)^k := by
  obtain ⟨C,hC,hc⟩ := liftAngle_bound (n:=n) hr R (jetCost J) k
  exact ⟨C,hC,fun S hS a ha => hc _ ha _ (angleMask_uniform hS ha.1)⟩

end Polygon.Transfer.NormalForm.Sectors.Annulus

namespace Polygon.Transfer.Shear.Billiard.Angular
open Real Set OrbitMark OrbitFactor CornerRate NormalForm.Sectors Hexagon.Packet.Spectral
open Hexagon.Packet.Strict MeasureTheory Annulus
open scoped ContDiff
variable {n : ℕ} [NeZero n] {B a : ℝ} {D : ℕ → ℝ} {z : space n} {i : Fin n}
    {u : FilterMask} {x : Plane}

def angleScreen (z : space n) (i : Fin n) (B a : ℝ) :=
  directionMask z i (bearings z i B) a

lemma angleScreen_one (ha : 0 < a) {b : ℝ} (hb : b ∈ bearings z i B)
    (hx : |bearing z i x-b| ≤ a) : (angleScreen z i B a).f x = 1 := by
  change (angleMask (bearings z i B) a (bearing z i x) : ℂ) = 1
  rw [angleMask_one ha hb hx,Complex.ofReal_one]

lemma angleScreen_zero (hx : Outside z i B (2*a) x) :
    (angleScreen z i B a).f x = 0 := by
  change (angleMask (bearings z i B) a (bearing z i x) : ℂ) = 0
  rw [angleMask_zero hx,Complex.ofReal_zero]

theorem angleScreen_spec (z : space n) (i : Fin n) (B : ℝ) (ha : 0 < a) :
    Screen z i B a (jetCost (charts n B).ncard) (angleScreen z i B a) := by
  have hs := bearings_card z i B
  obtain ⟨w,hw⟩ := angleMask_profile hs ha
  refine ⟨⟨w,by rw [hw];exact angleMask_uniform hs ha,?_⟩,
    directionMask_slices z i a hs,?_⟩
  · rw [hw]
    exact fun _ => rfl
  intro x hx b hb
  exact le_of_not_gt fun h => hx (angleScreen_one ha hb h.le)

lemma Screen.smooth (H : Screen z i B a D u) {δ : ℝ} (hd : δ ∈ Ioo (0:ℝ) π)
    (hx : centerFrame z i x ∈ Sector.cone δ) :
    ContDiffAt ℝ ∞ u.f x := by
  obtain ⟨w,hw,he⟩ := H.profile
  have eq : u.f = liftAngle z i w.f := funext he
  rw [eq]
  exact liftAngle_smooth hw.smooth hd hx

theorem Screen.jets {r : ℝ} (hr : 0 < r) (R : ℝ) (D : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : space n) (i : Fin n) (B a : ℝ) (u : FilterMask),
      Screen z i B a D u → a ∈ Ioc (0:ℝ) 1 →
      ∀ (x : Plane) (δ : ℝ), δ ∈ Ioo (0:ℝ) π →
      centerFrame z i x ∈ Sector.cone δ → r ≤ dist x (point (i+1) z) →
      dist x (point (i+1) z) ≤ R →
        ‖iteratedFDeriv ℝ k u.f x‖ ≤ C*(a⁻¹)^k ∧
        ‖iteratedFDeriv ℝ k (fun y => 1-u.f y) x‖ ≤ C*(a⁻¹)^k := by
  obtain ⟨C,hC,hc⟩ := liftAngle_bound (n:=n) hr R D k
  refine ⟨C,hC,fun z i B a u H ha x δ hd hx h₀ h₁ => ?_⟩
  obtain ⟨w,hw,he⟩ := H.profile
  have eq : u.f = liftAngle z i w.f := funext he
  have eq' : (fun y => 1-u.f y) = liftAngle z i (fun t => 1-w.f t) := by
    funext y
    simp only [he,bearing,liftAngle,Complex.ofReal_sub,Complex.ofReal_one]
  rw [← point_lens] at h₀ h₁
  rw [eq',eq]
  exact ⟨hc a ha w.f hw z i x δ hd hx h₀ h₁,
    hc a ha _ hw.compl z i x δ hd hx h₀ h₁⟩

end Polygon.Transfer.Shear.Billiard.Angular

