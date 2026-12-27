import Polygon.OrbitWordParamConeMovingMix
import Polygon.OrbitWordParamConePatch

/-! # Moving opening and ray angles in the physical transmission factors -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n] (D : Circuit n (m+1))

def movingSamples (G : Gates m) (θ : V m → Field m) (l s : Arms m) (h p : ℝ) (x : V m)
    (i : Fin (m+1)) (e : Bool) :=
  (√(rightRadius s x i * leftRadius l s x i))⁻¹ •
    (G i e).moving (θ x i e) (rightRadius s x i) (leftRadius l s x i) h (frequency p x i)

def movingSymbol (G : Gates m) (θ : V m → Field m) (l s : Arms m) (h p : ℝ) (x : V m) :=
  mix D (movingSamples G θ l s h p x)

def movingPulse (G : Gates m) (θ : V m → Field m) (l T s : Arms m) (h p : ℝ)
    (x : V m) (i : Fin (m+1)) (e : Bool) :=
  ((↑(2*π*h):ℂ)⁻¹ * phase (travelPhase l T s h p x i)) * movingSamples G θ l s h p x i e

def movingIntegral (G : Gates m) (θ : V m → Field m) {l T s : Arms m} {p : ℝ}
    (H : Chart l T s p) (b : V m → ℂ) (h : ℝ) :=
  ∫ x in H.g '' H.U, b x * mix D (movingPulse G θ l T s h p x)

theorem moving_integral (G : Gates m) (θ : V m → Field m) {l T s : Arms m} {p : ℝ}
    (H : Chart l T s p) (b : V m → ℂ) (h : ℝ) :
    movingIntegral D G θ H b h =
      H.integral (fun x => b x * movingSymbol D G θ l s h p x) h := by
  rw [movingIntegral,Chart.integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold movingPulse movingSymbol
  rw [mix_complex,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,inv_pow,
    phase_product,sum_travel]
  ring

variable {l s : Arms m} {a b K M h p : ℝ} {C : Cutoff}

theorem moving_center (G : Gates m) (θ : V m → Field m)
    (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (h p : ℝ) :
    radial l s • movingSymbol D G θ l s h p 0 =
      mix D (changing G (θ 0) s (incomingCut l s) h p) := by
  have he (i : Fin (m+1)) : leftRadius l s 0 i = incomingCut l s i := by
    rw [leftRadius,cuts_zero,heights_zero,Pi.zero_apply,radius_axis (sub_pos.mpr (hs _).2)]
    rfl
  have he' (i : Fin (m+1)) : rightRadius s 0 i = s i := by
    rw [rightRadius,cuts_zero,heights_zero,Pi.zero_apply,radius_axis (hs i).1]
  rw [←radial_cycle hs,movingSymbol,←mix_scale]
  apply congrArg (mix D)
  funext i e
  have hp : 0 < incomingCut l s i := sub_pos.mpr (hs (i-1)).2
  have hi := (hs i).1
  rw [movingSamples,he,he',frequency_zero,smul_inv_smul₀ (by positivity)]
  rfl

/-- All angle and opening changes may be as large as a constant times
√h at the central ray, independently at every joint. -/
def Controlled (C : Cutoff) (a b K M h : ℝ) (G : Gates m) : Prop :=
  ∀ θ : V m → Field m, Near D K h (θ 0) → ∀ l s, Admits a b l s →
    ∀ p, C.band.weight p ≠ 0 →
    ‖radial l s • movingSymbol D G θ l s h p 0 - ↑(angular D)‖ ≤ M*√h

theorem dynamic_control (hn : 5 ≤ n) (ha : 0 < a) (hK : 0 ≤ K) (hc : Away C) :
    ∃ (G : Gates m) (M : ℝ), 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Controlled D C a b K M h G := by
  obtain ⟨ε,hε,he⟩ := hc
  obtain ⟨G,M,hM,hg⟩ := motion_control D (b:=b) hn ha hε K hK
  refine ⟨G,M,hM,?_⟩
  filter_upwards [hg] with h hh θ hθ l s hs p hp
  rw [moving_center D G θ (hs.inside ha)]
  exact hh _ hθ _ _ (fun i => (hs i).1) (fun i => (hs (i-1)).2) p (he _ hp)

end Cone

end Polygon.Transfer.NormalForm
