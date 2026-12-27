import Polygon.OrbitShearReadAxis
import Polygon.OrbitShearReadItinerary

/-! # Actual billiard legs admit a cylinder itinerary in every transverse frame -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
open Real OrbitMark RegularTiles Billiard
variable {n : ℕ} [NeZero n] {K : Body} {L : Leg n} {x y : ℝ}

lemma launch_range (hn : 5 ≤ n) (hK : Regular n K) (ht : Trajectory K L 0)
    {j : ℕ} (hj : j < n) :
    (0 < L.length 0 * sin (bearing L-direction n j) → j+2 ≤ n) ∧
    (L.length 0 * sin (bearing L-direction n j) < 0 → 2 ≤ j) := by
  have ha : 0 ≤ bearing L := InnerProductGeometry.angle_nonneg _ _
  have hb := bearing_upper hn hK ht
  have hp : 0 < π/n := by positivity
  have hm : (n:ℝ)*(π/n) = π := mul_div_cancel₀ _ (by positivity)
  have hl : 0 ≤ L.length 0 := norm_nonneg _
  have h₀ : -(π/n) ≤ direction n j := by
    rw [direction,sub_mul,one_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hp.le]
  have h₁ : direction n j + 2*(π/n) ≤ π := by
    have hh : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    unfold direction
    linarith [mul_le_mul_of_nonneg_right hh hp.le]
  constructor
  · intro h
    by_contra! hu
    have he : (j:ℝ)+1=n := by exact_mod_cast (show j+1=n by omega)
    have hv : direction n j + 2*(π/n) = π := by
      unfold direction
      linarith [congrArg (fun a : ℝ => a*(π/n)) he]
    have hs := sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ -(bearing L-direction n j) by linarith)
      (show -(bearing L-direction n j) ≤ π by linarith)
    rw [sin_neg] at hs
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos hl (by linarith))
  · intro h
    by_contra! hu
    have he : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    have hv : direction n j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    exact h.not_ge (mul_nonneg hl (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))

lemma choose_frame (hn : 5 ≤ n) (hK : Regular n K) (ht : Trajectory K L 0)
    (h : Framed L x y) (hx : 0 < x) :
    ∃ (j : ℕ) (a : Bool) (F : Room) (u : ℝ), Has n j a F ∧ |u| = half n j a ∧
      F.locate 0 u = point L.start 0 ∧ F.speed x y = outgoing L := by
  obtain ⟨k,hk,h₁,h₂⟩ := framed_axes hn h
  obtain ⟨hl,hr⟩ := launch_range hn hK ht hk
  let X := J (up L.start k)
  let Y := up L.start k
  let z := L.length 0 * sin (bearing L-direction n k)
  let w := L.length 0 * cos (bearing L-direction n k)
  have he : outgoing L = z • X + w • Y := launch_split hn hK ht k
  obtain ⟨U,hU,hU'⟩ : ∃ U : Plane, (Enters L.start U Y ∧ Enters L.start U (-Y)) ∧ x • U = z • X := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with hh|hh
    · exact ⟨X,increasing hn _ (hl (by linarith)),by rw [hh]⟩
    · have hn' := hr (by linarith)
      have hm := decreasing hn L.start (by omega : k-2+2 ≤ n)
      rw [Nat.sub_add_cancel hn'] at hm
      exact ⟨-X,hm,by rw [hh,neg_smul,smul_neg,neg_neg]⟩
  obtain ⟨V,hV,hV'⟩ : ∃ V : Plane, Enters L.start U V ∧ y • V = w • Y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with hh|hh
    · exact ⟨Y,hU.1,by rw [hh]⟩
    · exact ⟨-Y,hU.2,by rw [hh,neg_smul,smul_neg,neg_neg]⟩
  obtain ⟨j,a,F,u,hF,hu,hp,hX,hY⟩ := hV
  exact ⟨j,a,F,u,hF,hu,hp,by rw [Room.speed,hX,hY,hU',hV',he]⟩

theorem read_all (hn : 5 ≤ n) (hK : Regular n K)
    (ht : Trajectory K L 0) (h : Framed L x y) (hx : 0 < x) :
    ∃ P : Itinerary n, P.casts x y := by
  obtain ⟨j,a,F,u,hF,hu,hp,hv⟩ := choose_frame hn hK ht h hx
  have htr : Trip 0 K (point L.finish 0) (F.locate 0 u) (F.speed x y) 1 L.word := by
    rw [hp,hv]
    exact ht
  obtain ⟨P,_,_,_,hP⟩ := itinerary hn hK hx hF hu htr
  exact ⟨P,hP⟩

theorem reads (hn : 5 ≤ n) (hK : Regular n K) : Reads n K :=
  fun ht _ h hx _ => read_all hn hK ht h hx

end Polygon.Transfer.Shear.Axis.Strips.Scan

namespace Polygon.Transfer.Shear.Axis
open Billiard
variable {n : ℕ} [NeZero n] {K : Body}

/-- Every physical leg in a regular polygon belongs to the canonical
atlas, including legs with an arbitrary number of proper reflections. -/
theorem physical_leg (hn : 5 ≤ n) (hK : Regular n K)
    {L : Leg n} (ht : Trajectory K L 0) : (canonical hn).available (Piece.single L) :=
  Strips.canonical_leg hn hK (Strips.Scan.reads hn hK) ht

/-- Every physical straight chain, allowing boundary seams. -/
theorem physical_piece (hn : 5 ≤ n) (hK : Regular n K)
    {P : Piece n} (ht : ∀ L ∈ P.start :: P.rest, L.word = [] ∨ Trajectory K L 0) :
    (canonical hn).available P :=
  Strips.canonical_piece hn hK (Strips.Scan.reads hn hK) ht

end Polygon.Transfer.Shear.Axis

