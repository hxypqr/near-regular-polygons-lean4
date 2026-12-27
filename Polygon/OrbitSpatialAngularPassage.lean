import Polygon.OrbitSpatialAngularTruncation

/-! # Bounds for a strict passage followed by the intervening chain -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

variable {D U V T : Op}

lemma enlarge (hA : Square A M) (he : M ≤ R) : Square A R :=
  fun ι b => ⟨(hA ι b).1,(hA ι b).2.trans he⟩

lemma clip_left (hu : ‖U‖ ≤ 1) (ha : ‖D‖ ≤ R) : ‖U*D‖ ≤ R :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans ha)

lemma clip_right (hv : ‖V‖ ≤ 1) (ha : ‖D‖ ≤ R) : ‖D*V‖ ≤ R :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ha)

lemma left_square (hu : ‖U‖ ≤ 1) (hm : 0 ≤ M) (ha : Square D M) : Square (U*D) M :=
  enlarge (ha.left U) (mul_le_of_le_one_left hm (pow_le_one₀ (norm_nonneg _) hu))

lemma right_square (hv : ‖V‖ ≤ 1) (hm : 0 ≤ M) (ha : Square D M) : Square (D*V) M :=
  enlarge (ha.right V) (mul_le_of_le_one_left hm (pow_le_one₀ (norm_nonneg _) hv))

lemma attach {p q : ℝ} (hr : 1 ≤ R) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : ‖T‖ ≤ R)
    (hd : ‖D‖ ≤ R*p) (hs : Square D (R*q)) :
    ‖D*T‖ ≤ R^3*p ∧ Square (D*T) (R^3*q) := by
  have h₀ : 0 ≤ R := zero_le_one.trans hr
  constructor
  · refine (norm_mul_le _ _).trans ((mul_le_mul hd ht (norm_nonneg _) (by positivity)).trans ?_)
    calc
      _ = R^2*p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide)) hp
  refine enlarge (hs.right T) ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by positivity : 0 ≤ R*q)).trans (le_of_eq ?_))
  ring

lemma attach_full (hr : 1 ≤ R) (hh : 0 < h) (ht : ‖T‖ ≤ R)
    (hd : ‖D‖ ≤ R) (hs : Square D (R/h)) :
    ‖D*T‖ ≤ R^3 ∧ Square (D*T) (R^3/h) := by
  simpa only [div_eq_mul_inv,mul_one] using
    attach (p:=1) (q:=h⁻¹) hr zero_le_one (by positivity) ht (by simpa using hd)
      (by rwa [← div_eq_mul_inv])

end Polygon.Transfer.NormalForm.Sectors.Angular

